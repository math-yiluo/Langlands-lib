import Langlands.Ngo.Counting.CompletedOrbit
import Langlands.Ngo.LieOrbital
import Langlands.Ngo.Counting.CompletedLang

/-! # Integral subgroups and stabilizer coordinates in the completed action -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open GaloisCocycle ActionStabilizer Endoscopy.StableOrbit Endoscopy.TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open MulAction ValuativeRel TwistedCoset _root_.Topology BaseChange.Unitary

universe u

set_option maxHeartbeats 1900000 in
/-- The integral subgroup in coefficient coordinates is Frobenius stable,
satisfies the Lang equation and reflects the original integral subgroup.
The stabilizer equivalence is compatible with Frobenius and rational descent. -/
def CompletedOrbitModelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let L := CompletedField F
    let τ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    (∀ z : L, τ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)) ∧
    ∀ (K : Type u) [Field K] [Algebra F K] [IsGalois F K] [TopologicalSpace K]
      (i : IsInducing (algebraMap F K)) (G : GroupScheme (Spec (.of F))) [IsAffine G.X.left]
      (N : IntegralModel ↥𝒪[F] F G) [Smooth N.group.X.hom]
      [ConnectedSpace (integralSpecialFibre F N.group).X.left],
      let B := G.affinePoints (CommAlgCat.of F K)
      letI : TopologicalSpace B := G.affinePointsTopologicalSpace _
      let H := G.affinePoints (CommAlgCat.of F L)
      let σ := G.affinePointAut τ
      let U := (N.baseChangeValued L).integralPoints.map (baseChangeCoeffEquiv F L G).toMonoidHom
      ∀ (E : fixedGroup Gal(K/F) B ≃* rational σ),
        (∀ a, ∃ h : rationalPoints G, a.val = sectionProjection K F ≫ h ∧
          (E a).val = sectionProjection L F ≫ h) →
        (∀ g ∈ U, σ g ∈ U) ∧ (∀ g ∈ U, ∃ d ∈ U, g * σ d = d) ∧
        (∀ a, E a ∈ integral σ U ↔ a ∈ lieIntegralSubgroup N K i) ∧
        ∀ (Z : Over (Spec (.of F))) [IsSeparated Z.hom] (b : SchemeAction G Z)
          (x : Over.mk (𝟙 (Spec (.of F))) ⟶ Z) (y : cover F L ⟶ Z),
          y = (fixedSection L x).val →
          ∀ (T : CommGroupScheme (Spec (.of F))) [IsAffine T.X.left]
            (t : T.toGrp ≅ fibreGroup b x) (M : IntegralModel ↥𝒪[F] F T.toGrp)
            [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre F M.group).X.left],
            letI := actionOnSections L b
            let s := rationalConjugate F L T.toGrp τ
            (∀ a ∈ (M.baseChangeValued L).integralPoints,
              ∃ d ∈ (M.baseChangeValued L).integralPoints, a * s d = d) ∧
            ∃ c : rationalPoints (baseChanged F L T.toGrp) ≃* stabilizer H y,
              (∀ a, (c a).val = (coefficientStabilizerEquiv L b x t
                (baseChangeCoeffEquiv F L T.toGrp a)).val) ∧
              (∀ a, (c (s a)).val = σ (c a).val) ∧
              ∀ a, (c (rationalExtend F L T.toGrp a)).val =
                (E (fixedStabilizerHomeomorph K b x i t a).val).val

end Langlands.Ngo.Counting
