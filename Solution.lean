module

public import FourDimensionalSTLC.Thm1_1

public section

namespace FourDimensionalSTLC
noncomputable section

/-- All three statements of the paper's first theorem, with every admissible
perturbation index rather than just one witness per jet order. -/
theorem theorem_1_1 :
    Trajectory.stlc 0 ∧
      (∀ k : ℕ, 1 ≤ k → sectionNonnegative k) ∧
      (∀ N k : ℕ, 2*k > N → jetAgreement k N ∧ ¬ Trajectory.stlc k) := by
  rcases theorem1_1_proved with ⟨hBase, hBarrier, _⟩
  refine ⟨hBase, hBarrier, ?_⟩
  intro N k hk
  have hk₁ : 1 ≤ k := by omega
  exact ⟨field_jet_agreement k N hk₁ hk,
    not_stlc_of_sectionNonnegative k (hBarrier k hk₁)⟩

end
end FourDimensionalSTLC
