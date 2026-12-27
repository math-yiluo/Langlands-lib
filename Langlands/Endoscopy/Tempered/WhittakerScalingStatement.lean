import Langlands.Endoscopy.Weighted.KostantPinning
import Langlands.Endoscopy.Tempered.RationalSplittingPinningStatement

/-! # The rational splitting from the Whittaker vector -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

open GroupScheme.Lie GroupScheme.LocalSplitCell Weighted

private local instance affineGa {K : Type u} [Field K] : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme _ 1

set_option maxHeartbeats 1500000 in
/-- The positive tangents for the Whittaker vector form a rational pinning,
rescaled by a Weyl-invariant and Galois-equivariant system on all roots. -/
def WhittakerScalingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero K] [IsAlgClosed K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
    [IsAffineHom P.torus.toGrp.X.hom], IsRationalSplitting P →
    let p := P.toSplitPinning
    let G := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
    let V := Additive (lieKernel G K)
    let X := p.pinning.rootVector
    let H := fun i => cocharacterLieVector (CommGroupScheme.groupHom (p.rootDatum.coroot i) ≫
      p.inclusion)
    ∀ β : LinearMap.BilinForm K V, (∀ h x y, β ⁅h, x⁆ y = β h ⁅x, y⁆) →
    ∀ Y : V, Y ∈ (⨆ a : p.base.support, weightSpace p.inclusion (-p.rootDatum.root a)) →
      (∀ a, β (X a) Y = 1) → (∀ σ : K ≃ₐ[F] K, baseChangeGaloisEquiv F K M σ Y = Y) →
      ∃ (b : p.rootIndex → Kˣ) (t : RootPinning p.inclusion p.rootDatum p.base),
        (∀ i, (b i : K) = β (H i) (H i) / 2) ∧
        (∀ i, ∀ e ∈ weightSpace p.inclusion (p.rootDatum.root i),
          ∀ f ∈ weightSpace p.inclusion (-p.rootDatum.root i),
          ⁅e, f⁆ = H i → (b i : K) = β e f) ∧
        (∀ (w : p.rootDatum.weylGroup) i, b (w.val.indexEquiv i) = b i) ∧
        (∀ (σ : K ≃ₐ[F] K) i, (b ((P.galoisAction σ).indexEquiv i) : K) = σ (b i : K)) ∧
        (∀ a, t.rootVector a = (b a : K) • X a) ∧
        IsRationalSplitting ({P with pinning := t} : GaloisPinningData F K M) ∧
        ∃ (c : p.base.support → ℤ) (r : RootPinning p.inclusion p.rootDatum p.base),
          let Q : GaloisPinningData F K M := {P with pinning := r}
          (∀ a, 0 < c a) ∧ IsPrincipalExpansion p c ∧
          (∀ a, r.rootVector a = (c a : K) • t.rootVector a) ∧
          IsRationalSplitting Q ∧ principalMinus Q.toSplitPinning = Y ∧
          Nonempty (KostantRootMaps Q.toSplitPinning c) ∧
          ∀ m : KostantRootMaps Q.toSplitPinning c,
            (∀ a, targetMapLinear (m.pos a) K (gaEpsilon K) = t.rootVector a) ∧
            ∑ a, targetMapLinear (m.neg a) K (gaEpsilon K) = Y

end Langlands.Endoscopy.Tempered
