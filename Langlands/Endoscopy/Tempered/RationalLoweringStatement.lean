import Langlands.Endoscopy.Tempered.RationalSplittingPinningStatement

/-! # A rational pinning adapted to a fixed opposite simple-root sum -/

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

set_option maxHeartbeats 1200000 in
/-- Fixedness of the specified lowering vector suffices for the rescaled
pinning to be rational. -/
def RationalLoweringStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero K] [IsAlgClosed K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
    [IsAffineHom P.torus.toGrp.X.hom], IsRationalSplitting P →
    let p := P.toSplitPinning
    let G := (GroupScheme.baseChange (algebraBaseMap F K)).obj M
    ∀ (b : p.base.support → K), (∀ a, b a ≠ 0) →
      ∀ y : p.base.support → Additive (lieKernel G K),
        (∀ a : p.base.support, y a ∈ weightSpace p.inclusion (-p.rootDatum.root a)) →
        (∀ a : p.base.support, ⁅p.pinning.rootVector a, y a⁆ = Lie.cocharacterLieVector
          (CommGroupScheme.groupHom (p.rootDatum.coroot a) ≫ p.inclusion)) →
        let Y := ∑ a, (b a)⁻¹ • y a
        (∀ σ : K ≃ₐ[F] K, Lie.baseChangeGaloisEquiv F K M σ Y = Y) →
        ∃ (c : p.base.support → ℤ) (t : RootPinning p.inclusion p.rootDatum p.base),
          let Q : GaloisPinningData F K M := {P with pinning := t}
          (∀ a, 0 < c a) ∧
          (∑ a : p.base.support, c a • p.rootDatum.coroot a = principalCocharacter p) ∧
          (∀ a, t.rootVector a = ((c a : K) * b a) • p.pinning.rootVector a) ∧
          IsRationalSplitting Q ∧ principalMinus Q.toSplitPinning = Y ∧
          ∀ (σ : K ≃ₐ[F] K) (a d : p.base.support),
            (P.galoisAction σ).indexEquiv a = d → σ (b a) = b d

end Langlands.Endoscopy.Tempered
