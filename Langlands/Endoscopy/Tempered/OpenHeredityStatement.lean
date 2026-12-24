import Langlands.Endoscopy.Tempered.InducedWhittakerStatement

/-! # Heredity along an open subgroup meeting all parabolic cosets -/
noncomputable section

namespace Langlands.Endoscopy.Tempered
open Induction Whittaker

universe h g

namespace InducedWhittaker

variable {H : Type h} [Group H] [TopologicalSpace H] {G : Type g} [Group G] [TopologicalSpace G]

/-- An open embedding identifying the small parabolic with the inverse image
of the large one, and identifying the two unipotents. The parabolic and
the image of the embedding generate the group in a single product. -/
structure OpenModel (B V : Subgroup H) (P U : Subgroup G) where
  e : H →* G
  openMap : Topology.IsOpenEmbedding e
  preimage : ∀ x, e x ∈ P ↔ x ∈ B
  cover : ∀ x : G, ∃ p : P, ∃ y : H, p.val * e y = x
  unipotent : V ≃* U
  commutes : ∀ v : V, (unipotent v).val = e v.val

variable {B V : Subgroup H} {P U : Subgroup G}

/-- The map on the two parabolics. -/
def OpenModel.inc (D : OpenModel B V P U) : B →* P where
  toFun b := ⟨D.e b.val, (D.preimage _).2 b.property⟩
  map_one' := Subtype.ext D.e.map_one
  map_mul' a b := Subtype.ext (D.e.map_mul a.val b.val)

end InducedWhittaker

open InducedWhittaker

/-- Transport the geometric heredity input, matching the two projections on
the inverse image of the Levi unipotent and the half moduli on the parabolic. -/
def OpenHeredityStatement : Prop :=
  ∀ {H M₀ : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group M₀]
    {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
    {B V : Subgroup H} {P U : Subgroup G} (D : OpenModel B V P U)
    (q₀ : B →* M₀) (q : P →* M) (δ₀ : SmoothCharacter ℂ B) (δ : SmoothCharacter ℂ P)
    (χ₀ : V →* ℂˣ) (χ : U →* ℂˣ) (N₀ : Subgroup M₀) (N : Subgroup M)
    (ψ₀ : N₀ →* ℂˣ) (ψ : N →* ℂˣ) (j : N₀ ≃* N),
    (∀ b : B, ∀ m : N₀, q₀ b = m.val → q (D.inc b) = (j m).val) →
    (∀ b, δ.toMonoidHom (D.inc b) = δ₀.toMonoidHom b) →
    (∀ v, χ (D.unipotent v) = χ₀ v) → (∀ m, ψ (j m) = ψ₀ m) →
    Cells B q₀ δ₀ V χ₀ N₀ ψ₀ → Cells P q δ U χ N ψ

end Langlands.Endoscopy.Tempered
