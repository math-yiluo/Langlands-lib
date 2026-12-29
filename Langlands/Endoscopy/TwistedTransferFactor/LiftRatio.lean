import Langlands.Endoscopy.TwistedTransferFactor.EmbeddingRatio

/-! # Comparison of a torus section with a map from the intermediary -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open _root_.Topology
universe u v y z

namespace RatioTorus

variable {W : Type u} [Group W] {A : Type v} [Group A] {Y : Type u} [AddCommGroup Y]
  {π : A →* W} {i : (Multiplicative Y →* ℂˣ) →* A} {B : Type y} [CommGroup B]
  (T : RatioTorus π i B) {U : Type z} [Group U] (p : U →* W)

/-- The coordinate of the image of a lift relative to the section. -/
def LiftRatio (g : W →* A) (φ : U →* A) (r : U → B) : Prop :=
  ∀ x, φ x = T.k (r x) * g (p x)

/-- A section and a homomorphism from the intermediary inducing the same
conjugation on the smaller torus. -/
structure Comparison [TopologicalSpace U] [TopologicalSpace W] [TopologicalSpace A]
    [TopologicalSpace B] [MulDistribMulAction W B] (g : W →* A) (φ : U →* A) : Prop where
  embedding : IsEmbedding T.k
  cont_section : Continuous g
  cont_map : Continuous φ
  section_over : ∀ w, π (g w) = w
  map_over : ∀ x, π (φ x) = p x
  act : T.Acts g (MulDistribMulAction.toMulAut W B)
  agree : ∀ x t, g (p x) * i t * (g (p x))⁻¹ = φ x * i t * (φ x)⁻¹

end RatioTorus

/-- The coordinate is unique, continuous and crossed multiplicative. On elements
over the identity it restricts to the specified inclusion. The last formula
allows simultaneous changes of the map and section by torus elements. -/
def LiftRatioStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {A : Type v} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] {Y : Type u} [AddCommGroup Y] {π : A →* W}
    {i : (Multiplicative Y →* ℂˣ) →* A} {B : Type y} [CommGroup B] [TopologicalSpace B]
    [MulDistribMulAction W B] (T : RatioTorus π i B) {U : Type z} [Group U] [TopologicalSpace U]
    (p : U →* W), Continuous p → ∀ (g : W →* A) (φ : U →* A), T.Comparison p g φ →
    (∃! r, T.LiftRatio p g φ r) ∧ ∀ r, T.LiftRatio p g φ r →
      Continuous r ∧ (∀ x y, r (x * y) = r x * p x • r y) ∧
      (∀ x, p x = 1 → ∀ t, φ x = i t → r x = T.ι t) ∧
      ∀ (g' : W →* A) (φ' : U →* A) r', T.LiftRatio p g' φ' r' →
      ∀ x a b, g' (p x) = T.k a * g (p x) → φ' x = T.k b * φ x → r' x = (b / a) * r x

end Langlands.Endoscopy.TwistedTransferFactor
