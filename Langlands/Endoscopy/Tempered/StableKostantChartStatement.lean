import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Endoscopy.Weighted.GeometricLie
import Langlands.Endoscopy.Weighted.KostantNormalization

/-! # A rational slice point in a Galois-stable geometric orbit -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter Weighted
open scoped _root_.CategoryTheory.MonObj _root_.Topology RationalLie GeometricLie

universe u

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 1800000 in
/-- The base change identifications form a Kostant chart, and the orbit
meets the pinned slice in a unique rational point. -/
def StableKostantChartStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K] [IsSepClosed K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
    [IsAffineHom P.torus.toGrp.X.hom],
    (∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P) → GoodCharacteristic K P.base →
    let p := P.toSplitPinning
    let e := Lie.kernelBaseChangeLinearEquiv F K M K
    ∀ z : RegularCartan p,
      (∀ σ : K ≃ₐ[F] K, ∃ g : GeometricLie.Points K M, g • e z.vector = σ • e z.vector) →
      ∃ C : KostantChart (K ≃ₐ[F] K) (GeometricLie.Points K M) (Additive (lieKernel M K)) z,
        C.group = (Lie.affineBaseChangeEquiv F K M K).symm ∧ C.lie = e.symm.toEquiv ∧
        ∃! y : RationalLie.Space M,
          IsKostantValue p z.vector (C.lie (GeometricLie.extend K M y).val) ∧
          ∃ g : GeometricLie.Points K M, g • (GeometricLie.extend K M y).val = e z.vector

end Langlands.Endoscopy.Tempered
