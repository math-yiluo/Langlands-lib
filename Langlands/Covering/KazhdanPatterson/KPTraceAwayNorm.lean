import Langlands.Covering.KazhdanPatterson.KPTraceCoverProjection
import Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit

/-! # Lifting quotient tests without changing a finite factor -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
universe w
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula KTheory NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity AdelicBlockDeterminantCharacter
open scoped NNReal Classical
open private insertPlace eval_insertPlace eval_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPTracePlaceSplit
open private scalarSection determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (v : HeightOneSpectrum (𝓞 K))
local notation "p" => kpAdelicGLEval r (Sum.inl v)
local notation "N" => determinantNorm K r

/-- The determinant norm with the contribution at `v` removed. -/
def kpTraceAwayNorm (r : ℕ) : AdelicGL K r →ₜ* ℝ≥0ˣ where
  toFun g := (determinantNorm K r) g / (determinantNorm K r) (insertPlace v r (kpAdelicGLEval r (.inl v) g))
  map_one' := by erw [map_one, map_one, map_one, map_one, div_one]
  map_mul' x y := by
    erw [map_mul, map_mul, map_mul (insertPlace v r), map_mul]
    exact mul_div_mul_comm _ _ _ _
  continuous_toFun := by
    have he : Continuous (kpAdelicGLEval r (.inl v)) := by
      have hc := (RestrictedProduct.continuous_eval (Sum.inl v)).comp
        (kpNumberFieldAdelicLinearHomeomorph (K := K) 1 r).symm.continuous
      exact hc.congr fun g => kpNumberFieldAdelicLinearHomeomorph_symm_apply 1 r _ g
    exact ((determinantNorm K r)).continuous.div' (((determinantNorm K r)).continuous.comp ((insertPlace v r).continuous.comp he))

theorem kpTraceAwayNorm_eq {a b : AdelicGL K r}
    (h : ∀ w : KTheory.NumberFieldPlace K, w ≠ .inl v → kpAdelicGLEval r w a = kpAdelicGLEval r w b) :
    kpTraceAwayNorm v r a = kpTraceAwayNorm v r b := by
  have he : a * (insertPlace v r (p a))⁻¹ = b * (insertPlace v r (p b))⁻¹ := by
    apply kpAdelicGL_ext
    intro w
    erw [map_mul, map_inv, map_mul, map_inv, eval_insertPlace, eval_insertPlace]
    by_cases hw : w = .inl v
    · subst w
      erw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, mul_inv_cancel, mul_inv_cancel]
    · erw [Pi.mulSingle_eq_of_ne hw, Pi.mulSingle_eq_of_ne hw, h w hw]
  change N a / N (insertPlace v r (p a)) = N b / N (insertPlace v r (p b))
  simpa only [map_mul, map_inv, div_eq_mul_inv] using congrArg (determinantNorm K r) he

private theorem kpTraceAwayNorm_section (hr : r ≠ 0) (t : ℝ≥0ˣ) :
    kpTraceAwayNorm v r (scalarSection t) = t := by
  change N (scalarSection t) / N (insertPlace v r (p (scalarSection t))) = t
  erw [determinantNorm_scalarSection hr, eval_scalarSection, map_one, map_one, div_one]

variable {n : ℕ} [NeZero n] {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

open Langlands.GroupScheme _root_.AlgebraicGeometry
private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance
open AdelicBlockDeterminantCharacter AdelicGroupPoints
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "P" => kpNumberFieldAdelicProjection D
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _

/-- Lift a quotient test with a weight depending only on the places other than `v`. -/
def kpTraceAwayLift (φ : ℝ≥0ˣ → ℂ) (f : M → ℂ) (g : E) : ℂ :=
  φ (kpTraceAwayNorm v r (P g)) * f (q g)

omit [Finite A] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  [∀ v, TopologicalSpace (D.localCocycle v).Extension] in
theorem HasCoverFactor.awayLift (φ : ℝ≥0ˣ → ℂ) {f : M → ℂ}
    {u : (D.localCocycle (.inl v)).Extension → ℂ} (hf : HasCoverFactor D v (f ∘ q) u) :
    HasCoverFactor D v (kpTraceAwayLift v D φ f) u := by
  intro a
  obtain ⟨c, hc⟩ := hf a
  refine ⟨φ (kpTraceAwayNorm v r (P (D.coverMap a))) * c, fun b hb => ?_⟩
  have he : kpTraceAwayNorm v r (P (D.coverMap b)) = kpTraceAwayNorm v r (P (D.coverMap a)) := by
    apply kpTraceAwayNorm_eq
    intro w hw
    rw [kpAdelicGLEval_projection_coverMap, kpAdelicGLEval_projection_coverMap, hb w hw]
  unfold kpTraceAwayLift
  rw [he, mul_assoc, ← hc b hb]
  rfl

include hOpen hπ in
theorem kpTraceAwayLift_spec (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] {φ : ℝ≥0ˣ → ℂ}
    (hφ : Continuous φ) (hφK : HasCompactSupport φ) (hφ1 : ∫ t, φ t ∂α = 1) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ f : M → ℂ, Continuous f → HasCompactSupport f →
      Continuous (kpTraceAwayLift v D φ f) ∧ HasCompactSupport (kpTraceAwayLift v D φ f) ∧
        kpTraceIsSplitAverage D α (kpTraceAwayLift v D φ f) f := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := (cov).t2Space
  let := (cov).locallyCompactSpace
  let := (cov).secondCountableTopology
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc,hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  intro f hf hK
  obtain ⟨j,_,hj,hker⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  let δ := (kpTraceAwayNorm v r).toMonoidHom.comp P
  have hc : Continuous δ := (kpTraceAwayNorm v r).continuous.comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have hdj (t) : δ (j t) = t := by
    change kpTraceAwayNorm v r (P (j t)) = t
    rw [hj, kpTraceAwayNorm_section v hr]
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  obtain ⟨d,hd⟩ := exists_kpTraceSplitEquiv δ q j hc hq (QuotientGroup.mk'_surjective _) hdj
    (by rw [QuotientGroup.ker_mk', hker])
  refine ⟨(hφ.comp hc).mul (hf.comp hq), ?_, j, ?_, hker, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      ((hφK.isCompact.prod hK.isCompact).image d.symm.continuous)
    intro g hg
    change φ (δ g) * f (q g) ≠ 0 at hg
    exact ⟨d g, by rw [hd]; exact ⟨subset_tsupport _ (left_ne_zero_of_mul hg),
      subset_tsupport _ (right_ne_zero_of_mul hg)⟩, d.symm_apply_apply _⟩
  · intro t
    rw [hj, determinantNorm_scalarSection hr]
  intro g
  have hqj (t) : q (j t) = 1 := (QuotientGroup.eq_one_iff _).mpr (by rw [hker]; exact ⟨t, rfl⟩)
  change f (q g) = ∫ t, φ (δ (j t * g)) * f (q (j t * g)) ∂α
  simp only [map_mul, hdj, hqj, one_mul]
  rw [integral_mul_const, integral_mul_right_eq_self, hφ1, one_mul]

end Langlands.KazhdanPatterson
