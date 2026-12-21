import Langlands.Endoscopy.Tempered.ExponentialFactorStatement
import Langlands.Endoscopy.Tempered.ExponentialProductStatement

/-! # Whittaker coordinates from a local exponential chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter NormedSpace Tempered
open scoped Pointwise _root_.Topology
universe g v

/-- A single exponential chart and a polarized lattice give the bracket
coordinates at all sufficiently small scales. Both the character on the
positive subgroup and the conjugator can vary with the scale. -/
def ExponentialCoordinatesStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    {A : Type v} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [IsUltrametricDist A]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]
    (i : E →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph E G)
    (b : E →+ E →+ E) (q : E →L[F] E) (L R : AddSubgroup E)
    (t : ℕ → Fˣ) (W S : Set E),
    Topology.IsEmbedding i → Function.Injective ρ → 0 ∈ e.source →
    (∀ x ∈ e.source, ρ (e x) = exp (i x)) →
    (∀ x y, i (b x y) = i x * i y - i y * i x) →
    IsOpen (L : Set E) → IsCompact (L : Set E) →
    (∀ x, q (q x) = q x) → (∀ x ∈ L, q x ∈ L) → (∀ z ∈ R, q z = 0) →
    Tendsto (fun n => (t n : F)) atTop (𝓝 0) → W ∈ 𝓝 (0 : E) → IsCompact S →
    ∀ᶠ n in atTop,
      let B := scaledSubgroup L (t n)
      ∀ (U Q : Subgroup G) (χ : U →* ℂˣ) (a : G) (α : AddChar E ℂˣ),
        let x := MulAut.conj a
        (∀ m, (∀ y ∈ B, α (b m y) = 1) ↔ m ∈ B ⊔ R) →
        (∀ v ∈ W, α ((t n : F) ^ 2 • v) = 1) →
        (∀ y ∈ B, x (e y) ∈ U ↔ q y = y) → (∀ y ∈ B, x (e y) ∈ Q ↔ q y = 0) →
        (∀ y ∈ B, ∀ u : U, x (e y) = u.val → (χ u)⁻¹ = α y) →
        (∀ y ∈ B, q y = 0 → α y = 1) →
        ∃ (K : OpenSubgroup G) (M J : AddSubgroup E),
          WhittakerCoordinates U χ Q K a e B M R J b α ∧ t n • S ⊆ (M : Set E)

end Langlands.Endoscopy.Generic
