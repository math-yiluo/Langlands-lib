import Langlands.Endoscopy.Tempered.MokSignsStatement

/-! # Ordering the constituents in the three critical cases -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization MokComponents

universe j

/-- Order all constituents, then retain just the active determinant coordinates.
The rank-one list in the second case has no such coordinates. -/
def CriticalLabelsStatement : Prop :=
  ∀ {ι : Type j} [Fintype ι] (B : Signs ι) (r : ℕ), Fintype.card ι = r →
    (B.Pattern .regular → ∀ q : ℕ, Fintype.card {i // B.mult i = 2} = q →
      1 ≤ q ∧ q ≤ r ∧ ∃ tag : Fin r ≃ ι,
        (∀ i, B.mult i = 2 ↔ ∃ k, tag k = i ∧ k.val < q) ∧
        (B.special = false → B.MokLabels (odd1 q r) tag)) ∧
    (B.Pattern .symplecticDouble → ∃ hr : 1 ≤ r, ∃ tag : Fin r ≃ ι,
      let i := tag ⟨0, hr⟩
      ¬ B.good i ∧ B.mult i = 2 ∧ (∀ j, j ≠ i → B.good j ∧ B.mult j = 1) ∧
      (B.special = false → B.MokLabels (odd2 r) (fun k => tag k.val))) ∧
    (B.Pattern .orthogonalTriple → ∃ hr : 1 ≤ r, ∃ tag : Fin r ≃ ι,
      let i := tag ⟨0, hr⟩
      B.good i ∧ B.mult i = 3 ∧ (∀ j, j ≠ i → B.good j ∧ B.mult j = 1) ∧
      (B.special = false → B.MokLabels (odd3 r) tag))

end Langlands.Endoscopy.Tempered
