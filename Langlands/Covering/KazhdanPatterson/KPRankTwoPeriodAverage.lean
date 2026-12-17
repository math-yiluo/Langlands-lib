import Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodSplit
import Langlands.Analysis.Local.QuotientProductFactor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported NNReal

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula
  GeneralLinearGroupPoints Langlands.QuotientIntegration
open private period_measure from Langlands.Covering.KazhdanPatterson.KPRankTwoPeriodSplit
open private isDiscrete_rational_range from Langlands.Global.AdelicGLBorelBandCounting

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
local notation "D" => MonoidHom.range (AdelicGL.rational F n)
local notation "N" => AdelicGL.determinantNormOne F n
local notation "Δ" => adelicDeterminantNormOneRational F n
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "Γ" => canonicalRationalSubgroup F G
local notation "H" => AdelicGroupPoints F G
local notation "hGL" => isConnectedReductive_generalLinear F (Fin n)
local notation "δ" => canonicalSubgroupHaarMeasure F G centralSplitTorusCharacter hGL
local notation "e" => adelicHomeomorph F n
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin n) _
private local instance : (δ).IsHaarMeasure :=
  canonicalSubgroupHaarMeasure_isHaarMeasure F G centralSplitTorusCharacter hGL

/-- The canonical period can be evaluated at any representative. -/
theorem canonicalPeriod_mk (f : C_c(H, ℂ)) (g : H) :
    canonicalPeriod hGL f (LeftCosetSpace.mk Γ g) =
      ∫ r : Γ, f (g⁻¹ * (r.val * g)) ∂(δ) := by
  let u := fun x : H => ∫ r : Γ, f (x⁻¹ * (r.val * x)) ∂(δ)
  apply out_mk_eq (u := u) _ g
  intro c hc x
  let a : Γ := ⟨c,hc⟩
  let w := fun r : Γ => f (x⁻¹ * (r.val * x))
  calc
    u (c * x) = ∫ r : Γ, w (a⁻¹ * (r * a)) ∂(δ) := by
      simp only [u, w, a, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    _ = ∫ r : Γ, w (a⁻¹ * r) ∂(δ) := integral_mul_right_eq_self (fun r => w (a⁻¹ * r)) a
    _ = u x := integral_mul_left_eq_self w a⁻¹

private def rationalUnitEquiv : D ≃ₜ* Δ where
  toFun q := ⟨rationalUnit q, q.property⟩
  invFun q := ⟨q.val.val, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_val.subtype_mk _

private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : LocallyCompactSpace ℝ≥0ˣ := by
  let : LocallyCompactSpace {a : ℝ // 0 < a} := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace
private local instance : T2Space (N) :=
  (normOneAdelicHomeomorph F n).symm.toHomeomorph.isEmbedding.t2Space

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]

/-- The compact test on the determinant-norm-one matrices obtained by
integrating the split scalar in the adelic scheme test. -/
def ordinarySplitAverage (hn : n ≠ 0) (f : C_c(H, ℂ)) : C_c(↥N, ℂ) :=
  let s := (kpTraceNormSplit (K := F) hn).trans (e).symm
  compactIntegralFullFactor ℝ≥0ˣ α
    ⟨⟨f ∘ s, f.continuous.comp s.continuous⟩, f.hasCompactSupport.comp_homeomorph s.toHomeomorph⟩

variable [MeasurableSpace (AdelicGL.determinantNormOne F n)] [BorelSpace (AdelicGL.determinantNormOne F n)]

private theorem period_integral (hn : n ≠ 0) (w : Γ → ℂ) (hc : Continuous w) (hs : HasCompactSupport w) :
    (∫ r, w r ∂(δ)) = (periodHaarFactor F α hn : ℂ) *
      ∫ q : Δ, ∫ t, w (periodCoordinates hn (t, rationalUnitEquiv.symm q)) ∂α ∂Measure.count := by
  let : MeasurableSpace (D) := borel _
  let : BorelSpace (D) := ⟨rfl⟩
  let : Countable (D) :=
    Function.Surjective.countable (MonoidHom.ofInjective (AdelicGL.rational_injective F n)).surjective
  let : DiscreteTopology (D) := isDiscrete_iff_discreteTopology.mp (isDiscrete_rational_range F n)
  let : MeasurableSingletonClass (D) := ⟨fun x => (isOpen_discrete {x}).measurableSet⟩
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure (D)) :=
    ⟨fun _ h => Measure.count_apply_lt_top.mpr h.finite_of_discrete⟩
  let a := periodCoordinates (F := F) hn
  let b := (rationalUnitEquiv (F := F) (n := n)).toHomeomorph.toMeasurableEquiv
  have hb : MeasurePreserving b Measure.count Measure.count := by
    refine ⟨b.measurable, ?_⟩
    ext S hS
    rw [Measure.map_apply b.measurable hS, Measure.count_apply (b.measurable hS),
      Measure.count_apply hS, Set.encard_preimage_of_bijective b.bijective]
  have hi : Integrable (w ∘ a) (α.prod Measure.count) :=
    (hc.comp a.continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph a.toHomeomorph)
  rw [period_measure α hn, integral_smul_nnreal_measure,
    integral_map (show Measurable a from a.continuous.measurable).aemeasurable hc.aestronglyMeasurable]
  change periodHaarFactor F α hn • (∫ p, (w ∘ a) p ∂α.prod Measure.count) = _
  rw [integral_prod_symm _ hi, ← hb.integral_comp']
  exact Complex.real_smul

/-- Integrating a two-sided translate on the canonical subgroup gives a counting
integral of the corresponding translate of the split average. -/
theorem ordinarySplitAverage_translate (hn : n ≠ 0) (f : C_c(H, ℂ)) (x y : N) :
    (∫ r : Γ, f ((e).symm x.val * (r.val * (e).symm y.val)) ∂(δ)) =
      (periodHaarFactor F α hn : ℂ) *
        ∫ q : Δ, ordinarySplitAverage α hn f (x * (q.val * y)) ∂Measure.count := by
  let w := fun r : Γ => f ((e).symm x.val * (r.val * (e).symm y.val))
  have hc : Continuous w := f.continuous.comp
    (continuous_const.mul (continuous_subtype_val.mul continuous_const))
  have hs : HasCompactSupport w :=
    ((f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft ((e).symm x.val))).comp_homeomorph
      (Homeomorph.mulRight ((e).symm y.val))).comp_isClosedEmbedding
        (isClosed_canonicalRationalSubgroup F G centralSplitTorusCharacter hGL).isClosedEmbedding_subtypeVal
  refine (period_integral α hn w hc hs).trans (congrArg (_ * ·) ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  change _ = ∫ t, f ((e).symm (kpTraceNormSplit hn (t, x * (q.val * y)))) ∂α
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  let p := (t, rationalUnitEquiv.symm q)
  let b := splitCentreRationalSubgroupHomeomorph F n (Nat.pos_of_ne_zero hn)
  have h : e (periodCoordinates hn p).val = kpTraceNormSplit hn (t, q.val) :=
    congrArg Subtype.val (b.apply_symm_apply (rationalNormSplit hn p))
  dsimp only [w]
  apply congrArg f
  apply (e).injective
  rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply, h,
    ← kpTraceNormSplit_one hn x, ← kpTraceNormSplit_one hn y, ← map_mul, ← map_mul]
  simp [Prod.mk_mul_mk]

/-- The two quotient averages at corresponding representatives. -/
theorem quotientAverage_ordinarySplitAverage (hn : n ≠ 0) (f : C_c(H, ℂ)) (y : N) :
    quotientAverage Γ δ f (LeftCosetSpace.mk Γ ((e).symm y.val)) =
      (periodHaarFactor F α hn : ℂ) *
        quotientAverage Δ Measure.count (ordinarySplitAverage α hn f) (Quotient.mk _ y) := by
  simpa only [Subgroup.coe_one, map_one, one_mul] using! ordinarySplitAverage_translate α hn f 1 y

/-- The period on any norm-one representative is a sum over the norm-one
rational subgroup after integrating out the split centre. -/
theorem canonicalPeriod_ordinarySplitAverage (hn : n ≠ 0) (f : C_c(H, ℂ)) (y : N) :
    canonicalPeriod hGL f (LeftCosetSpace.mk Γ ((e).symm y.val)) =
      (periodHaarFactor F α hn : ℂ) *
        ∫ q : Δ, ordinarySplitAverage α hn f (y⁻¹ * (q.val * y)) ∂Measure.count := by
  rw [canonicalPeriod_mk]
  simpa only [Subgroup.coe_inv, map_inv] using ordinarySplitAverage_translate α hn f y⁻¹ y

end Langlands.KazhdanPatterson.RankTwoMoments
