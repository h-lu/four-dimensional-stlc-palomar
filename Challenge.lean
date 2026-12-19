module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Finite-jet determination of small-time local controllability in four dimensions

The fixed base system with two bounded measurable controls can reach a whole
neighborhood of the origin in every positive time budget. Adding any even
monomial x^(2k) to the fourth drift coordinate prevents negative fourth
coordinates on the section x = 0 for sufficiently short times. For any order
N, each perturbation with 2k > N has the same derivatives as the base fields
through order N yet is not small-time locally controllable.

Source: Haibo Lu, Theorem 1.1, doi:10.5281/zenodo.25391005.
Theorem 1.2 and Corollary 1.3 are outside the scope of this declaration.
-/

namespace FourDimensionalSTLC

open MeasureTheory

noncomputable section

abbrev State := Fin 4 → ℝ
abbrev Control := Fin 2 → ℝ

@[simp] def x (p : State) : ℝ := p 0
@[simp] def y (p : State) : ℝ := p 1
@[simp] def h (p : State) : ℝ := p 2
@[simp] def z (p : State) : ℝ := p 3

def qPlus (p : State) : ℝ := 2 * x p * h p + y p
def qMinus (p : State) : ℝ := 2 * x p * h p + 4 * y p
def squareCost (u : ℝ) (p : State) : ℝ :=
  ((1 + u) / 2) * (qPlus p)^2 + ((1 - u) / 2) * (qMinus p)^2

def baseDrift (p : State) : State :=
  ![0, h p, 0, (qPlus p)^2 / 2 + (qMinus p)^2 / 2 - (x p)^2 * (y p)^2]
def controlOne (p : State) : State :=
  ![1, 0, 0, (qPlus p)^2 / 2 - (qMinus p)^2 / 2]
def controlTwo (_p : State) : State := ![0, 0, 1, 0]
def ez : State := ![0, 0, 0, 1]
def pertDrift (k : ℕ) (p : State) : State :=
  baseDrift p + (if k = 0 then 0 else (x p)^(2*k)) • ez

def rhs (k : ℕ) (p : State) (u v : ℝ) : State :=
  pertDrift k p + u • controlOne p + v • controlTwo p

/-- The measurable bounded controls from the paper. The bound is imposed almost everywhere
on the time interval, so changing a control on a null set is immaterial. -/
def admissible (u : ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ AEStronglyMeasurable v volume ∧
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → (|u t| ≤ 1 ∧ |v t| ≤ 1)

/-- An absolutely continuous trajectory, recorded coordinatewise, satisfying the vector
ODE almost everywhere on `(0,T]`. This is the standard Carathéodory notion used in §1. -/
structure Trajectory (k : ℕ) (T : ℝ) where
  path : ℝ → State
  initial : path 0 = 0
  ac : ∀ i : Fin 4, AbsolutelyContinuousOnInterval (fun t => path t i) 0 T
  controlU : ℝ → ℝ
  controlV : ℝ → ℝ
  controls : admissible controlU controlV T
  equation : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 T →
    ∀ i : Fin 4, HasDerivAt (fun s => path s i) (rhs k (path t) (controlU t) (controlV t) i) t

namespace Trajectory

instance : CoeFun (Trajectory k T) (fun _ => ℝ → State) := ⟨Trajectory.path⟩

def endpoint (γ : Trajectory k T) : State := γ.path T

def reachable (k : ℕ) (T : ℝ) : Set State :=
  {p | ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧ ∃ γ : Trajectory k τ, γ.endpoint = p}

def reachesInExactly (k : ℕ) (T : ℝ) : Set State :=
  {p | ∃ γ : Trajectory k T, γ.endpoint = p}

def stlc (k : ℕ) : Prop := ∀ T > 0, (0 : State) ∈ interior (reachable k T)

end Trajectory


/-- The three polynomial vector fields of the paper, with `j=0` the drift and
`j=1,2` the two controlled fields.  Index `k=0` is the base system and `k≥1`
means the perturbation `x^(2k)e_z`. -/
def field (k : ℕ) : Fin 3 → State → State
  | 0 => pertDrift k
  | 1 => controlOne
  | 2 => controlTwo

def jetAgreement (k N : ℕ) : Prop :=
  ∀ (j : Fin 3) (n : ℕ), n ≤ N →
    iteratedFDeriv ℝ n (field k j) 0 = iteratedFDeriv ℝ n (field 0 j) 0

def sectionNonnegative (k : ℕ) : Prop :=
  ∃ Tₖ : ℝ, 0 < Tₖ ∧
    ∀ T : ℝ, 0 < T → T ≤ Tₖ →
      ∀ p ∈ Trajectory.reachable k T, x p = 0 → 0 ≤ z p

/-- All three statements of the paper's first theorem, with every admissible
perturbation index rather than just one witness per jet order. -/
theorem theorem_1_1 :
    Trajectory.stlc 0 ∧
      (∀ k : ℕ, 1 ≤ k → sectionNonnegative k) ∧
      (∀ N k : ℕ, 2*k > N → jetAgreement k N ∧ ¬ Trajectory.stlc k) := by
  sorry

end
end FourDimensionalSTLC
