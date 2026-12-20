import Langlands.Endoscopy.Tempered.SplitDirectionsStatement
import Langlands.Analysis.UltrametricMatrixPower

/-! # Principal conjugation along a geometric sequence of lattices -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
namespace Langlands.Endoscopy.SplitBC
open Filter NormedSpace Tempered

/-- An expanding upper factor and a shrinking opposite factor. The next
upper factor is represented at the current level by a uniformly enlarged
ball. The radii use the entrywise maximum norm. -/
def SplitContractionStatement : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
    [CompleteSpace F] (b : Family) (n : ℕ)
    (e : OpenPartialHomeomorph (lieSpace b n F) (points b n F))
    (a : Fˣ →* points b n F) (L : AddSubgroup (lieSpace b n F)),
    0 ∈ e.source → e 0 = 1 → (∀ M ∈ e.source, (e M).val.val = exp M.val) →
    PrincipalAction a → IsOpen (L : Set (lieSpace b n F)) → IsCompact (L : Set (lieSpace b n F)) →
    let U := unipotent b n F
    let P := oppositeBorel b n F
    (∀ᶠ M in 𝓝 (0 : lieSpace b n F), ∀ t : Fˣ,
      let z := a t * e M * (a t)⁻¹
      (z ∈ U ↔ ∀ i j, j ≤ i → M.val i j = 0) ∧
      (z ∈ P ↔ ∀ i j, i < j → M.val i j = 0)) →
    ∃ (s : Fˣ) (δ C : ℝ), 0 < δ ∧ 1 ≤ C ∧ ‖(s : F)‖ < 1 ∧
      Tendsto (fun k : ℕ => ((s ^ k : Fˣ) : F)) atTop (𝓝 0) ∧
      (∀ (t : Fˣ) M, ‖M‖ ≤ δ * ‖(t : F)‖ → M ∈ scaledSubgroup L t) ∧
      (∀ (t : Fˣ) M, M ∈ scaledSubgroup L t → ‖M‖ ≤ C * ‖(t : F)‖) ∧
      ∀ K : ℕ → OpenSubgroup (points b n F),
        (∀ᶠ k in atTop, ∀ g : points b n F, a (s ^ k) * g * (a (s ^ k))⁻¹ ∈ K k ↔
          g ∈ e '' (scaledSubgroup L (s ^ k) : Set (lieSpace b n F))) →
        (∀ u : U, ∀ᶠ k in atTop, u.val ∈ K k) ∧
        (∀ H : OpenSubgroup (points b n F), ∀ᶠ k in atTop, ∀ p : P, p.val ∈ K k → p.val ∈ H) ∧
        ∀ᶠ k in atTop,
          (∀ u : U, u.val ∈ K k → u.val ∈ K (k+1)) ∧
          (∀ p : P, p.val ∈ K (k+1) → p.val ∈ K k) ∧
          ∀ u : U, u.val ∈ K (k+1) →
            ∃ M : lieSpace b n F, ‖M‖ ≤ C * ‖((s ^ k : Fˣ) : F)‖ ∧
              (∀ i j, j ≤ i → M.val i j = 0) ∧ u.val = a (s ^ k) * e M * (a (s ^ k))⁻¹

end Langlands.Endoscopy.SplitBC
