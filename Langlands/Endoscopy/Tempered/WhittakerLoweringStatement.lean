import Langlands.Endoscopy.Weighted.KostantPinning

/-! # The Whittaker vector and the two signed root maps -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Weighted
open GroupScheme.Lie GroupScheme.LocalSplitCell
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u

private local instance affineGa {K : Type u} [Field K] : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

set_option maxHeartbeats 1200000 in
/-- The unit simple character determines the inverse-pairing coefficients.
The positive and negative tangents used for the Weyl lifts have reciprocal
scalings. -/
def WhittakerLoweringStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    let V := Additive (lieKernel G K)
    let X := p.pinning.rootVector
    ∀ β : LinearMap.BilinForm K V, (∀ h x y, β ⁅h, x⁆ y = β h ⁅x, y⁆) →
    ∀ Y : V, Y ∈ (⨆ a : p.base.support, weightSpace p.inclusion (-p.rootDatum.root a)) →
      (∀ a, β (X a) Y = 1) →
      ∃ y : p.base.support → V,
        let b := fun a => β (X a) (y a)
        (∀ a : p.base.support, y a ∈ weightSpace p.inclusion (-p.rootDatum.root a)) ∧
        (∀ a : p.base.support, ⁅X a, y a⁆ = cocharacterLieVector
          (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)) ∧
        (∀ a, b a ≠ 0) ∧ Y = ∑ a, (b a)⁻¹ • y a ∧
        ∀ c, IsPrincipalExpansion p c → ∀ t : RootPinning p.inclusion p.rootDatum p.base,
          (∀ a, t.rootVector a = ((c a : K) * b a) • X a) →
          let q : SplitPinning G := {p with pinning := t}
          Nonempty (KostantRootMaps q c) ∧
          ∀ (m : KostantRootMaps q c) (a : p.base.support),
            targetMapLinear (m.pos a) K (gaEpsilon K) = b a • X a ∧
            targetMapLinear (m.neg a) K (gaEpsilon K) = (b a)⁻¹ • y a

end Langlands.Endoscopy.Tempered
