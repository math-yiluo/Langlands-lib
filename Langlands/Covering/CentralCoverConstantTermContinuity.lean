import Langlands.Covering.CentralCoverLocalFinitenessStatement
import Langlands.Global.IntertwiningDifference.ConstantTermInvariance
import Langlands.Analysis.SmoothIntervalParameterIntegral

/-! # Continuity and radical invariance of covering constant terms -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.QuotientIntegration

/-- Averaging a continuous function invariant under the lift of the rational subgroup
over its compact rational quotient yields a continuous function invariant under the
lift of the adelic subgroup. -/
def CoverConstantTermContinuityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine H.X.left]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left],
    CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E],
    let A := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
    let Γ := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
    ∀ (jH : A →* E), Continuous jH →
    ∀ (φ : E → ℂ), Continuous φ → (∀ r : Γ, ∀ e : E, φ (jH r.val * e) = φ e) →
    Continuous (coverSubgroupConstantTerm j jH φ) ∧
      ∀ a : A, ∀ e : E, coverSubgroupConstantTerm j jH φ (jH a * e) = coverSubgroupConstantTerm j jH φ e

theorem coverConstantTermContinuity : CoverConstantTermContinuityStatement.{u, v} := by
  intro F _ _ G H _ _ _ j _ hQ E _ _ _ A Γ jH hjH φ hφ hφR
  let V := SubgroupFunctor.range j
  let Q := AdelicSubgroupPoints.RationalQuotient F G V
  have hclosed : IsClosed (A : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : IsClosed (A : Set (AdelicGroupPoints F G)) := hclosed
  let : LocallyCompactSpace A := hclosed.locallyCompactSpace
  let : PolishSpace A := hclosed.polishSpace
  let : CompactSpace Q := hQ
  let : BorelSpace Q := AdelicSubgroupPoints.rationalQuotientBorelSpace F G V
  let ν := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V
  let : IsProbabilityMeasure ν :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G V
  let J (e : E) : Q → ℂ := LeftCosetSpace.lift Γ (fun a : A => φ (jH a * e)) (by
    intro r a
    rw [map_mul, mul_assoc, hφR r])
  have hJ : Continuous (fun x : E × Q => J x.1 x.2) := by
    rw [← (IsOpenQuotientMap.id.prodMap (LeftCosetSpace.isOpenQuotientMap_mk Γ)).continuous_comp_iff]
    exact hφ.comp ((hjH.comp continuous_snd).mul continuous_fst)
  have hCT : coverSubgroupConstantTerm j jH φ = fun e => ∫ q : Q, J e q ∂ν := by
    funext e
    change (∫ q : Q, φ (jH (Quotient.out q) * e) ∂ν) = _
    exact integral_congr_ae (Eventually.of_forall fun q => congrArg (J e) (Quotient.out_eq q))
  rw [hCT]
  constructor
  · let Jc (e : E) : C(Q, ℂ) := ⟨J e, hJ.comp (continuous_const.prodMk continuous_id)⟩
    have hJc : Continuous Jc := ContinuousMap.continuous_of_continuous_uncurry Jc hJ
    exact (Langlands.Analysis.compactContinuousIntegralCLM ν).continuous.comp hJc
  · intro a e
    let : (Measure.haar : Measure A).IsMulRightInvariant :=
      AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient F G V
    have hT : MeasurePreserving (LeftCosetSpace.rightTranslate Γ a) ν ν := by
      have h := LeftCosetSpace.measurePreserving_rightTranslate_haarQuotientMeasure Γ
        (AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G V) a
      refine ⟨h.measurable, ?_⟩
      unfold ν AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure
        AdelicSubgroupPoints.rationalQuotientHaarMeasure
      rw [Measure.map_smul, h.map_eq]
      exact h.measurable.aemeasurable
    have hJa : J (jH a * e) = J e ∘ LeftCosetSpace.rightTranslate Γ a := by
      funext q
      obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
      rw [Function.comp_apply, LeftCosetSpace.rightTranslate_mk]
      change φ (jH n * (jH a * e)) = φ (jH (n * a) * e)
      rw [map_mul, mul_assoc]
    change (∫ q : Q, J (jH a * e) q ∂ν) = ∫ q : Q, J e q ∂ν
    rw [hJa]
    exact hT.integral_comp (LeftCosetSpace.rightTranslateHomeomorph Γ a).measurableEmbedding _

end Langlands.Covering.CentralCover
