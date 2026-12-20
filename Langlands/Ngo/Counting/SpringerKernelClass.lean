import Langlands.Ngo.Counting.TwistedKernelClass
import Langlands.Ngo.Counting.SpringerCosets
import Langlands.GroupScheme.Loop.SpringerCriterion

/-! # The kernel class map for geometric affine Springer points -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy
open Endoscopy.LocalDuality
open GroupScheme.Loop GroupScheme.FppfTorsor Local
open scoped _root_.CategoryTheory.Obj

universe u

set_option maxHeartbeats 4000000 in
/-- The geometric affine Springer fibre carries the class map for twisted
objects when the integral orbit condition is preserved by Frobenius. -/
def SpringerKernelClassStatement : Prop :=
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
        ∀ j, IsCompletedPointMap F T.toGrp j →
          ∀ s, ActsOnGeometricTwists b hb M hM τ s →
            ∀ a, IsFrobeniusComparison (separableInertia F) Fr j s φ a →
              ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
                [LocallyOfFiniteType G.X.hom] (f : T.toGrp ⟶ G)
                [IsClosedImmersion f.hom.hom.left]
                (N : IntegralModel ↥𝒪[F] F G) [GeometricallyConnected N.group.X.hom],
                N.IsSmooth →
                let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f)
                let ρ := rationalConjugate F E G τ
                let U := (N.baseChangeValued E).integralPoints
                let Q := fun c => (schemeH1Map F (SeparableClosure F) f c).val =
                  neutral Gal(SeparableClosure F/F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
                let B := (N.baseChangeValued E).baseChangeModel b hb
                let J := geometricModel b hb M
                let A : CommAlgCat (CommRingCat.of K) := CommAlgCat.of K K
                letI := geometricModel_comm b hb M
                letI := geometricModel_smooth b hb M hM
                ∀ (S : SpringerDatum (k := CommRingCat.of K) B.group) [IsSeparated S.V.hom]
                  (C : Over (Spec (CommRingCat.of (PowerSeries K)))) [IsSeparated C.hom] (χ : S.V ⟶ C)
                  (H : S.CentralizerFamily J.group χ),
                  (GroupScheme.baseChange (Spec.algebraMap (PowerSeries K) E)).map H.hom ≫
                    B.genericIso.hom = J.genericIso.hom ≫ (GroupScheme.baseChange (baseMap F E)).map f →
                  let R := fun g => S.IntegralOrbit (A := A) (rationalLoopEquiv B g)
                  (∀ g, R g → R (ρ g)) →
                  let X := S.fibre.toFunctor.obj A
                  letI := (H.functorAction Set.univ).action A
                  ∃ D : X → rationalPoints (baseChanged F E G) ⧸ U,
                    Function.Injective D ∧ (∀ z m, D (κ z • m) = t z • D m) ∧
                    (∀ m g, D m = QuotientGroup.mk g ↔ m.val = ofCoset (k := CommRingCat.of K)
                      B.group A (QuotientGroup.mk (rationalLoopEquiv B g))) ∧
                    (∀ g, (∃ m, D m = QuotientGroup.mk g) ↔ R g) ∧
                    ∃ (δ : X ≃ X) (hδ : ∀ p m, δ (p • m) = s p • δ m),
                      (∀ m g, D m = QuotientGroup.mk g → D (δ m) = QuotientGroup.mk (ρ g)) ∧
                      (∀ δ' : X ≃ X, (∀ m g, D m = QuotientGroup.mk g →
                        D (δ' m) = QuotientGroup.mk (ρ g)) → δ' = δ) ∧
                      (∀ m : X, ∃ n : ℕ, 0 < n ∧ (δ : X → X)^[n] m = m) ∧
                      (∀ (m : X) (p : geometricTwists b hb M hM), p • m = m → IsOfFinOrder p) ∧
                      KernelClassesOnCosets s a Q κ t ρ U X δ hδ D

end Langlands.Ngo.Counting
