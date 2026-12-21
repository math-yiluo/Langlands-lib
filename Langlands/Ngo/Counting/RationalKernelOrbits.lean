import Langlands.Ngo.Counting.GeometricTorusKernel
import Langlands.Ngo.Counting.FixedGeometricTwists
import Langlands.Ngo.Counting.RationalTwistedCosets
import Langlands.Ngo.Counting.RationalTwistTransport

/-! # Rational coset models indexed by the cohomological kernel -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open ValuativeRel GroupTheory Endoscopy.TwistedConjugacy Endoscopy.LocalDuality

universe u r

set_option maxHeartbeats 3400000 in
/-- Each neutral class admits representatives and trivializations giving a rational
coset model. The actions associated with one class are rationally conjugate. -/
def RationalKernelOrbitsStatement : Prop :=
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
        let uT := rationalExtend F E T.toGrp
        let π := κ.comp uT
        ∀ j, IsCompletedPointMap F T.toGrp j →
          ∀ s, ActsOnGeometricTwists b hb M hM τ s →
            ∀ a, IsFrobeniusComparison (separableInertia F) Fr j s φ a →
              ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
                [LocallyOfFiniteType G.X.hom] (f : T.toGrp ⟶ G) [IsClosedImmersion f.hom.hom.left]
                (N : IntegralModel ↥𝒪[F] F G) [GeometricallyConnected N.group.X.hom], N.IsSmooth →
                let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F E)).map f)
                let ρ := rationalConjugate F E G τ
                let i := rationalExtend F E G
                let U := (N.baseChangeValued E).integralPoints
                let Q := fun c => (schemeH1Map F (SeparableClosure F) f c).val =
                  neutral Gal(SeparableClosure F/F) (G.affinePoints (CommAlgCat.of F (SeparableClosure F)))
                ∀ (X : Type r) [MulAction (geometricTwists b hb M hM) X] (δ : X ≃ X)
                  (D : X → rationalPoints (baseChanged F E G) ⧸ U) (R : _ → Prop),
                  Function.Injective D → (∀ z m, D (κ z • m) = t z • D m) →
                  (∀ g, (∃ m, D m = QuotientGroup.mk g) ↔ R g) →
                  (∀ m g, D m = QuotientGroup.mk g → D (δ m) = QuotientGroup.mk (ρ g)) →
                  π.ker = M.integralPoints ∧ π.range = TwistedCoset.rational s ∧
                  ∀ c, Q c →
                    (∃ z, (a c).val = GroupTheory.twistClass s (κ z)) ∧
                    ∀ z, (a c).val = GroupTheory.twistClass s (κ z) →
                      (∃ g, t z * ρ g = g) ∧
                      HasRationalCosets i N.integralPoints ρ U δ D R (κ z) (t z) ∧
                      ∀ g, t z * ρ g = g →
                        ∃ d, DescendsConjugation uT i t g d ∧ Function.Injective d ∧
                          (∀ d', DescendsConjugation uT i t g d' → d' = d) ∧
                          (∃ q : FixedTwist (κ z) δ ≃ ↥(translatedLocus i N.integralPoints g R),
                            (∀ m h, (q m).val = QuotientGroup.mk h ↔
                              D m.val = QuotientGroup.mk (g * i h)) ∧
                            ∀ x m n, π x • m.val = n.val ↔ d x • (q m).val = (q n).val) ∧
                          ∀ z' g' d', (a c).val = GroupTheory.twistClass s (κ z') →
                            t z' * ρ g' = g' → DescendsConjugation uT i t g' d' →
                            ∃ y h, y * z * (rationalConjugate F E T.toGrp τ y)⁻¹ = z' ∧
                              t y * g = g' * i h ∧ ∀ x, d' x = h * d x * h⁻¹

end Langlands.Ngo.Counting
