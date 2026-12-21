import Langlands.Ngo.Counting.CompletedLang
import Langlands.Ngo.Counting.GeometricPicardProjection
import Langlands.Group.TwistedCoset

/-! # Rational points of the geometric group of twists -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel Function

universe u

set_option maxHeartbeats 1400000 in
/-- The rational points of the torus modulo integral points of the model
are precisely the fixed geometric twists, by the generic loop class map. -/
def FixedGeometricTwistsStatement : Prop :=
  ∀ {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [ValuativeRel F]
    [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K])) [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (e : CompletedField F ≃ₐ[F] LaurentSeries K) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let E := LaurentSeries K
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) →
    ∀ (τ : E ≃ₐ[F] E), (∀ z, e (σ z) = τ (e z)) →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
      ∀ (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
        let κ := geometricTwistClass b hb M hM
        let π := κ.comp (rationalExtend F E T.toGrp)
        ∀ s, ActsOnGeometricTwists b hb M hM τ s →
          Surjective κ ∧ κ.ker = (M.baseChangeValued E).integralPoints ∧
          π.ker = M.integralPoints ∧ π.range = TwistedCoset.rational s ∧
          ∃ q : rationalPoints T.toGrp ⧸ M.integralPoints ≃* TwistedCoset.rational s,
            ∀ z, (q (QuotientGroup.mk z)).val = π z

end Langlands.Ngo.Counting
