import Langlands.Endoscopy.Tempered.OrbitCellStatement

/-! # Conjugating a lattice along a cocharacter in a local chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter Tempered
open scoped Pointwise _root_.Topology
universe g

/-- Bounds on the positive and opposite directions give the three filtration
conditions and uniform coordinates for the next positive factor. -/
def ChartContractionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (e : OpenPartialHomeomorph E G) (a : Fˣ →* G) (d : Fˣ → E →L[F] E)
    (U Q : Subgroup G) (q : E →L[F] E) (L : AddSubgroup E) (C : ℝ),
    0 ∈ e.source → e 0 = 1 → IsOpen (L : Set E) → IsCompact (L : Set E) → 0 < C →
    (∀ (t : Fˣ) y, y ∈ e.source → d t y ∈ e.source → e (d t y) = a t * e y * (a t)⁻¹) →
    (∀ᶠ y in 𝓝 (0 : E), ∀ t : Fˣ,
      (a t * e y * (a t)⁻¹ ∈ U ↔ q y = y) ∧ (a t * e y * (a t)⁻¹ ∈ Q ↔ q y = 0)) →
    (∀ t : Fˣ, ‖(t : F)‖ ≤ 1 → ∀ y,
      (q y = y → ‖d t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (C * ‖y‖)) ∧
      (q y = 0 → ‖d t y‖ ≤ C * ‖y‖)) →
    (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ u : U,
      Tendsto (fun n : ℕ => (a (s ^ n))⁻¹ * u.val * a (s ^ n)) atTop (𝓝 1)) →
    ∃ (s : Fˣ) (S : Set E),
      let t := fun n : ℕ => s ^ n
      ‖(s : F)‖ < 1 ∧ IsCompact S ∧ Tendsto (fun n => (t n : F)) atTop (𝓝 0) ∧
      ∀ K : ℕ → OpenSubgroup G,
        (∀ᶠ n in atTop, ∀ g : G, a (t n) * g * (a (t n))⁻¹ ∈ K n ↔
          g ∈ e '' (scaledSubgroup L (t n) : Set E)) →
        (∀ u : U, ∀ᶠ n in atTop, u.val ∈ K n) ∧
        (∀ J : OpenSubgroup G, ∀ᶠ n in atTop, ∀ p : Q, p.val ∈ K n → p.val ∈ J) ∧
        ∀ᶠ n in atTop,
          (∀ u : U, u.val ∈ K n → u.val ∈ K (n+1)) ∧
          (∀ p : Q, p.val ∈ K (n+1) → p.val ∈ K n) ∧
          ∀ u : U, u.val ∈ K (n+1) →
            ∃ y ∈ t n • S, q y = y ∧ u.val = a (t n) * e y * (a (t n))⁻¹

end Langlands.Endoscopy.Generic
