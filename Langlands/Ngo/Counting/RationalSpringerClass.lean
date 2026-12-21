import Langlands.Ngo.Counting.SpringerKernelClass
import Langlands.Ngo.Counting.SpringerOrbitTransport

/-! # The cohomology class of a twisted affine Springer point over a finite field -/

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
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.Limits

/-- The valuation extension used for the map of integral bases. -/
theorem modelValuationExtension (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E] :
    (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) := by
  constructor
  intro x y
  change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
    ValuativeRel.valuation E (algebraMap F E x) ≤ ValuativeRel.valuation E (algebraMap F E y)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

set_option maxHeartbeats 4500000 in
/-- At fixed Laurent coordinates the comparison and Frobenius action exist
uniformly for all the indicated ambient actions and sections. -/
def RationalSpringerClassAt {K F : Type u} [Field K] [Field F] [ValuativeRel F]
    [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K]))
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (e : CompletedField F ≃ₐ[F] LaurentSeries K) (Fr : Gal(SeparableClosure F/F))
    (τ : LaurentSeries K ≃ₐ[F] LaurentSeries K) : Prop :=
  let E := LaurentSeries K
  letI := modelValuationExtension F E
  let r := Spec.algebraMap ↥𝒪[F] ↥𝒪[E]
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_hT : IsTorus T.toGrp)
    (M : IntegralModel ↥𝒪[F] F T.toGrp) [GeometricallyConnected M.group.X.hom] (hM : M.IsSmooth),
    let κ := geometricTwistClass b hb M hM
    let φ := κ.comp (rationalTransport T.toGrp e).toMonoidHom
    ∃ j s a, IsCompletedPointMap F T.toGrp j ∧ ActsOnGeometricTwists b hb M hM τ s ∧
      IsFrobeniusComparison (separableInertia F) Fr j s φ a ∧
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
        ∀ (V : Over (Spec (CommRingCat.of ↥𝒪[F]))) [IsSeparated V.hom]
          (α : SchemeAction N.group V) (x : 𝟙_ _ ⟶ V) (W : V.left.Opens),
          let S := springerFromModel α x r b W
          letI : IsAffineHom ((GroupScheme.baseChange b).obj
            ((GroupScheme.baseChange r).obj N.group)).X.hom := B.affine
          letI : IsSeparated S.V.hom := by
            have : IsSeparated (pullback.snd V.hom r) := by infer_instance
            change IsSeparated (pullback.snd (pullback.snd V.hom r) b)
            infer_instance
          ∀ (C : Over (Spec (CommRingCat.of (PowerSeries K)))) [IsSeparated C.hom] (χ : S.V ⟶ C)
            (H : S.CentralizerFamily J.group χ),
            (GroupScheme.baseChange (Spec.algebraMap (PowerSeries K) E)).map H.hom ≫
              B.genericIso.hom = J.genericIso.hom ≫ (GroupScheme.baseChange (baseMap F E)).map f →
            let project := fun g => (baseChangeCoeffEquiv F E G g).left ≫
              N.genericIso.inv.hom.hom.left ≫ pullback.fst N.group.X.hom (Spec.algebraMap ↥𝒪[F] F)
            let R := fun g => ExtendsTranslate α x (modelPuncture r (Spec.algebraMap ↥𝒪[E] E))
              (project g⁻¹)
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

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] Langlands.Henniart.Laumon.laurentSeriesAlgebra
attribute [local instance] Langlands.Henniart.Laumon.laurentSeries_valuativeExtension


set_option maxHeartbeats 2500000 in
/-- The geometric Frobenius comparison over a finite residue field gives
the kernel class on the affine Springer fibre of an integral action. -/
def RationalSpringerClassStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [IsAlgClosure k K],
    let F := LaurentSeries k
    let L := CompletedField F
    let E := LaurentSeries K
    let b := (laurentDiscIso K).hom
    ∃ (hb : Spec.algebraMap (PowerSeries K) E ≫ b = Spec.algebraMap ↥𝒪[E] E)
      (e : L ≃ₐ[F] E),
      (∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) ∧
      ∀ (Fr : Gal(SeparableClosure F/F)),
        LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
          Galois.FiniteField.geometricFrobenius 𝓀[F] →
        let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
        ∃ τ : E ≃ₐ[F] E, (∀ z, e (σ z) = τ (e z)) ∧
          (∀ z n, (τ z).coeff n = Galois.FiniteField.geometric k K (z.coeff n)) ∧
          GeometricLocalH1At k b hb e Fr τ ∧ RationalSpringerClassAt b hb e Fr τ

end Langlands.Ngo.Counting
