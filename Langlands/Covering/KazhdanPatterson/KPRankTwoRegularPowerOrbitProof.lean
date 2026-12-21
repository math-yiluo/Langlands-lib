import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularPowerOrbitStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularSplitProof
import Langlands.Covering.KazhdanPatterson.KPArchCommonLevel

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory BaseChange JacquetLanglands KPArchRadial RankTwoMoments
open TraceFormula Filter AdelicBlockDeterminantCharacter GeneralLinear Global.PrimitiveAdelicHeight
open private cofinite_sum from Langlands.Covering.KazhdanPatterson.KPArchCommonLevel
open private finprod_places from Langlands.Covering.KazhdanPatterson.KPJointAdelicTest
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Finite
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
local notation "D" => C.datum
local notation "Γ" => kpPureArchimedeanSubgroup C.datum
local notation "S" => kpArchimedeanPlaces K
local notation "E" => (D).cocycle.Extension
local notation "I" => NumberField.InfinitePlace K

private theorem factors_extended (h : kpJointFiniteData C f u) :
    (D).IsGenuineLocalFactors C.ε.val⁻¹ (finiteCoverExtension D C.ε.val u) := by
  constructor
  · rintro (v|v)
    · exact h.2.1 v
    · exact kpTraceTailUnit_genuine D C.ε.val _
  · apply cofinite_sum
    have hl := Sum.inl_injective.tendsto_cofinite.eventually
      (eventually_adelicTameLinearLevel_eq (K := K) n 2)
    filter_upwards [h.2.2, hl] with v hv hj g hg
    obtain ⟨ha,hg⟩ := ((D).mem_liftedLevel_iff (.inl v) g).mp hg
    rw [hj] at hg
    change u v g = 1
    rw [hv.2 g (determinant_mem_unitSubgroup _ hg), kpTraceTailUnit, ite_eq_left hg,
      ha, map_one, inv_one, Units.val_one]

private theorem factor_on_family (h : kpJointFiniteData C f u) {b : Γ → ℂ} {k : E → ℂ}
    (hk : ∀ (g : Γ) (y : kpFiniteAdelicCover D),
      k (g.val * y.val) = b g * finiteCoverTensor D C.ε.val⁻¹ u y)
    (x : Γ) (g : (D).RestrictedLocalCovers) :
    k (x.val * (D).coverMap g) = b (x * kpArchAssembly D (fun v => g (.inr v))) *
      ∏ᶠ v, u v (g (.inl v)) := by
  let y := (D).restrictIn (S)ᶜ g
  have hy : (D).coverMap y ∈ kpFiniteAdelicCover D := by
    change AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D ((D).coverMap y)) = 1
    rw [show y = (D).restrictIn (S)ᶜ g from rfl, projection_coverMap_restrictIn_compl]
    apply infinite_idempotentRestrict_of_fst_eq_zero
    simp
  let w : kpFiniteAdelicCover D := ⟨(D).coverMap y, hy⟩
  have he : kpArchFamily D (fun v => g (.inr v)) = (D).restrictIn S g := by
    apply RestrictedProduct.ext
    rintro (v|v)
    · exact (RestrictedProductCocycleData.restrictIn_apply_of_notMem g (by simp [kpArchimedeanPlaces])).symm
    · exact (RestrictedProductCocycleData.restrictIn_apply_of_mem g
        (show Sum.inr v ∈ kpArchimedeanPlaces K from ⟨v,rfl⟩)).symm
  have hsplit : (kpArchAssembly D (fun v => g (.inr v))).val * w.val = (D).coverMap g := by
    change (D).coverMap (kpArchFamily D _) * (D).coverMap ((D).restrictIn (S)ᶜ g) = _
    rw [he, (D).coverMap_restrictIn_mul_restrictIn_compl]
  have hmul : x.val * (D).coverMap g = (x * kpArchAssembly D (fun v => g (.inr v))).val * w.val := by
    rw [Subgroup.coe_mul, mul_assoc, hsplit]
  rw [hmul, hk]
  apply congrArg (_ * ·)
  have hf := factors_extended h
  have hh : (D).restrictedTensor (finiteCoverExtension D C.ε.val u) ((D).coverMap y) =
      finiteCoverTensor D C.ε.val⁻¹ u w := finiteCoverExtension_eval D hf w
  rw [← hh, hf.restrictedTensor_coverMap, finprod_places _ (hf.hasFiniteMulSupport y)]
  have hone (v : I) : finiteCoverExtension D C.ε.val u (.inr v) (y (.inr v)) = 1 := by
    have hv : y (.inr v) = 1 := RestrictedProductCocycleData.restrictIn_apply_of_notMem g
      (fun h => h ⟨v,rfl⟩)
    rw [hv, finiteCoverExtension, kpTraceTailUnit]
    change (if (1 : GeneralLinear 2 (placeCompletion K (.inr v))) ∈
      GeneralLinearGroup.integralSubgroup (Fin 2) (kpNumberFieldIntegralRings (.inr v))
      then (((C.ε.val 1)⁻¹ : ℂˣ) : ℂ) else 0) = 1
    rw [ite_eq_left (Subgroup.one_mem _), map_one, inv_one, Units.val_one]
  rw [Finset.prod_eq_one (fun v _ => hone v), mul_one]
  apply finprod_congr
  intro v
  have hv : y (.inl v) = g (.inl v) :=
    RestrictedProductCocycleData.restrictIn_apply_of_mem g (by simp [kpArchimedeanPlaces])
  rw [hv]
  rfl

end Finite

/-- Normalized split averages on the two groups have matching power orbits
for arbitrary finite data satisfying the local matching and tail conditions. -/
theorem kpRankTwoRegularPowerOrbit : KPRankTwoRegularPowerOrbitStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ hr d z hc hz hd _ _ α _ f u h b k hk a F U A B
  have hpair : kpJointFactoredPair C.datum hr C.ε.val A B f u F U := by
    refine ⟨?_,?_,h.2.2⟩
    · intro g hg
      let y : AdelicGL.determinantNormOne K 2 := ⟨g,hg⟩
      have he : (kpTraceNormSplit hr).symm g = (1,y) := by
        rw [← show kpTraceNormSplit hr (1,y) = g from kpTraceNormSplit_one _ y,
          ContinuousMulEquiv.symm_apply_apply]
      dsimp only [F]
      rw [kpJointFullLinearTest_normalized, he]
      rfl
    · intro g hg
      let q := QuotientGroup.mk' (kpSplitCentreLift C.datum)
      let m := q (C.datum.coverMap g)
      change determinantNorm K 2 (kpNumberFieldAdelicProjection C.datum (C.datum.coverMap g)) = 1 at hg
      have he : d (C.datum.coverMap g) = (1,m) := by rw [kpTraceCoverSplit_apply, hg]
      have hm (t : ℝ≥0ˣ) : d.symm (t,m) = (z t).val * C.datum.coverMap g := by
        apply d.injective
        rw [d.apply_symm_apply, map_mul, hd, he, Prod.mk_mul_mk, mul_one, one_mul]
      have hmul : U m = (n : ℂ)⁻¹ * kpTraceSplitAverage d α k m := integral_const_mul _ _
      rw [hmul, kpTraceSplitAverage, kpSplitIntegral_eq_pow α (NeZero.pos n), Complex.real_smul,
        Complex.ofReal_natCast, inv_mul_cancel_left₀ (NeZero.ne (n : ℂ))]
      dsimp only [B]
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      rw [hm]
      exact factor_on_family h hk _ g
  refine ⟨hpair, fun x hx => ?_⟩
  obtain ⟨s,hs,horb⟩ := (kpArchRegularSplit K n hζ C z hc hz).2 x hx
  refine ⟨s,hs,?_⟩
  have hstar := hs.choose_spec
  refine jointPowerComparison_of_factored C.datum C.rationalLift
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor)
    hr C.levels C.proj (fun t => Subtype.ext t.property) (kpRegular_of_regular_pow hx) hx
    (kpTrace_good_power C hx) hs.choose hstar.1 hpair ?_
    (fun v => kpTraceFiniteMatch.to_place C v (h.1 v) hx (hstar.2.2 v))
  intro ν _ _
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  refine (horb α b t).trans ?_
  apply congrArg (_ * ·)
  apply integral_congr_ae
  filter_upwards with r
  apply congrArg (fun y => b (z (r ^ n) * y))
  apply congrArg (kpArchAssembly C.datum)
  funext v
  rw [starOrbit_out, kpJointConjugate, hstar.2.1]
  rfl

end Langlands.KazhdanPatterson
