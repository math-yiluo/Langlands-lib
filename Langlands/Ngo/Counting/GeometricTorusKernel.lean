import Langlands.Ngo.Counting.GeometricLocalH1
import Langlands.Endoscopy.LocalDuality.TorusCup

/-! # The kernel test for geometric twists of a torus -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality

universe u

set_option maxHeartbeats 2200000 in
/-- For every compatible comparison, the kernel in local cohomology is
detected on Laurent representatives of the corresponding geometric twists. -/
def GeometricTorusKernelStatement : Prop :=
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
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_hT : IsTorus T.toGrp)
        (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
        let κ := geometricTwistClass b hb M hM
        let φ := κ.comp (rationalTransport T.toGrp e).toMonoidHom
        Function.Surjective κ ∧
        ∀ j, IsCompletedPointMap F T.toGrp j →
          ∀ s, ActsOnGeometricTwists b hb M hM τ s →
            ∀ a, IsFrobeniusComparison (separableInertia F) Fr j s φ a →
              ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
                [LocallyOfFiniteType G.X.hom] (f : T.toGrp ⟶ G),
                let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f)
                let ρ := rationalConjugate F E G τ
                ∀ c z, (a c).val = twistClass s (κ z) →
                  let h := (schemeH1Map F (SeparableClosure F) f c).val =
                    neutral Gal(SeparableClosure F/F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
                  (h ↔ ∃ g, g⁻¹ * ρ g = t z) ∧
                  ∀ (N : IntegralModel ↥𝒪[F] F G) [GeometricallyConnected N.group.X.hom],
                    N.IsSmooth → (h ↔ ∃ g, g⁻¹ * t z * ρ g ∈ (N.baseChangeValued E).integralPoints)

end Langlands.Ngo.Counting
