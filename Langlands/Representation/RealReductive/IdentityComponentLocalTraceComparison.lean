import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.EllipticCartanNormalizerComponents
import Langlands.Representation.RealReductive.FullSliceLocalTraceDensity
import Langlands.Representation.RealReductive.IdentityComponentCompactCartanFormula
import Langlands.Representation.RealReductive.IdentityComponentConstituentTraceClass
import Langlands.Representation.RealReductive.SubgroupIntegratedTrace
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

noncomputable section

open Function Langlands.Analysis.OperatorIdeals MeasureTheory MeasureTheory.Measure Set
  TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
attribute [local instance] connectedComponentNormal

/-- The identity component of `⁰G` has trivial split Lie component. -/
theorem lieSplitComponent_identityComponent_zeroReductive (hI : R.IsInnerType) :
    (R.zeroReductive hI).identityComponent.lieSplitComponent = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  rw [(R.zeroReductive hI).finrank_identityComponent_lieSplitComponent,
    R.zeroReductive_lieSplitComponent hI, finrank_bot]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by a point of `⁰G` pulls back tests on its identity component. -/
def zeroGroupIdentityComponentConjugateTest (hI : R.IsInnerType) (a : R.zeroGroup) :
    TestFunction (R.zeroReductive hI).identityComponent 1 →ₗ[ℂ]
      TestFunction (R.zeroReductive hI).identityComponent 1 where
  toFun f := by
    let R₀ := R.zeroReductive hI
    let S := R₀.identityComponent
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let : T2Space G := R.t2Space
    let := R₀.expChartedSpace
    let := R₀.lieGroup ∞
    let := S.expChartedSpace
    let b := normalSubgroupConjugation H a
    have htest := (S.mem_testFunction_of_fullSlice (R.zeroGroup_identityComponent_zeroReductive hI)
      (R.lieSplitComponent_identityComponent_zeroReductive hI)).mp f.property
    let F := extendIdentityComponentByZero f.val
    have hF : ContMDiff 𝓘(ℝ, R₀.lieAlgebra) 𝓘(ℝ, ℂ) ∞ F :=
      R₀.contMDiff_extendIdentityComponentByZero htest.1
    refine ⟨f.val ∘ b, (S.mem_testFunction_of_fullSlice
      (R.zeroGroup_identityComponent_zeroReductive hI)
      (R.lieSplitComponent_identityComponent_zeroReductive hI)).mpr
      ⟨?_, htest.2.comp_homeomorph b⟩⟩
    have he (y : H) : F (a * (y : R.zeroGroup) * a⁻¹) = f.val (b y) :=
      extendIdentityComponentByZero_coe f.val (b y)
    rw [show f.val ∘ b = _ from (funext he).symm]
    exact R₀.contMDiff_restrict_identityComponent
      (hF.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The pointwise character comparison uses only local trace pairings on the
identity component at the conjugates of the point in question. -/
theorem identityComponent_localTrace_sum_of_compressionTraceSum
    (hconn : R.IsConnectedRealPoints) (hI : R.IsInnerType)
    {δ : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (C : Submodule ℂ δ.Space) (hC : IsClosed (C : Set δ.Space))
    (hstab : ∀ g ∈ H, ∀ x ∈ C, (δ.restrict R.zeroGroup).action g x ∈ C)
    (p : δ.Space →L[ℂ] C) (hpi : ∀ x : C, p x = x) (θ : H → ℂ)
    (hθ : let S := (R.zeroReductive hI).identityComponent
      IsLocalRegularTraceDensity (R := S)
        ((δ.restrict R.zeroGroup).subrepresentation H C hC hstab)
        (1 : S.splitComponent →* ℂˣ) ((R.zeroGroupIdentityComponentMeasure μ).comap
          S.zeroGroup.subtype) θ)
    (r : R.zeroGroup ⧸ H → R.zeroGroup) (c : ℂ)
    (hsum : letI := hC.completeSpace_coe
      ∀ (T : δ.Space →L[ℂ] δ.Space), IsTraceClass T →
        conjugateCompressionTraceSum (δ.restrict R.zeroGroup).action C.subtypeL p H r T =
          c * operatorTrace T) :
    ∀ x : H, R.IsRegular ((x : R.zeroGroup) : G) →
      normalSubgroupCharacterSum H r θ x = c * Θ (x : R.zeroGroup) := by
  classical
  let R₀ := R.zeroReductive hI
  let S := R₀.identityComponent
  let ρ := δ.restrict R.zeroGroup
  let σ := ρ.subrepresentation H C hC hstab
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let ν := μH.comap S.zeroGroup.subtype
  let : Finite (R.zeroGroup ⧸ H) := (compactCartanIdentityComponent R₀).2.2.1
  let : Fintype (R.zeroGroup ⧸ H) := Fintype.ofFinite _
  let : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  let : CompleteSpace C := hC.completeSpace_coe
  let : ν.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentSlice hI μ
  let hH := R₀.isOpen_connectedComponentOfOne
  have htop : S.zeroGroup = ⊤ := R.zeroGroup_identityComponent_zeroReductive hI
  have hs : S.lieSplitComponent = ⊥ := R.lieSplitComponent_identityComponent_zeroReductive hI
  let e := S.fullSliceEquiv htop
  have hme : MeasurableEmbedding (Subtype.val : S.zeroGroup → H) :=
    e.toHomeomorph.measurableEmbedding
  have hνmap : MeasurePreserving (Subtype.val : S.zeroGroup → H) ν μH := by
    refine ⟨hme.measurable, ?_⟩
    change (μH.comap (Subtype.val : S.zeroGroup → H)).map Subtype.val = μH
    rw [hme.map_comap, Subtype.range_coe, htop, Subgroup.coe_top, Measure.restrict_univ]
  let a (q : R.zeroGroup ⧸ H) := normalSubgroupConjugation H (r q)
  let Ψ := normalSubgroupCharacterSum H r θ
  have hreg (y : H) : S.IsRegular y ↔ R.IsRegular ((y : R.zeroGroup) : G) :=
    (R₀.isRegular_identityComponent_iff y).trans (R.isRegular_zeroReductive_iff hI y)
  have hregconj (q : R.zeroGroup ⧸ H) {y : H} (hy : S.IsRegular y) :
      S.IsRegular ((a q).symm y) := by
    apply (hreg _).mpr
    have he := R.weylDiscriminant_conj hconn ((r q : R.zeroGroup) : G)⁻¹ ((y : R.zeroGroup) : G)
    simpa only [IsRegular, a, normalSubgroupConjugation_symm_coe, Subgroup.coe_mul,
      Subgroup.coe_inv, inv_inv] using he.trans_ne ((hreg y).mp hy)
  intro x hx
  have hxS := (hreg x).mpr hx
  choose U hxU _ htrace using fun q => hθ.2 ((a q).symm x) (hregconj q hxS)
  let W : Set H := S.regularSet ∩ ⋂ q, (a q).symm ⁻¹' (U q : Set H)
  have hW : IsOpen W := S.isOpen_regularSet.inter
    (isOpen_iInter_of_finite fun q => (U q).isOpen.preimage (a q).symm.continuous)
  have hxW : x ∈ W := ⟨hxS, mem_iInter.mpr hxU⟩
  have hcontΨ : ContinuousOn Ψ W := by
    rw [show Ψ = (fun y : H => ∑ q, θ ((a q).symm y)) from
      funext fun _ => finsum_eq_sum_of_fintype _]
    refine continuousOn_finsetSum _ fun q _ => hθ.1.comp (a q).symm.continuous.continuousOn ?_
    exact fun y (hy : y ∈ W) => hregconj q hy.1
  have hcontΘ : ContinuousOn (fun y : H => c * Θ (y : R.zeroGroup)) W :=
    continuousOn_const.mul (hΘ.1.comp continuous_subtype_val.continuousOn
      (fun y hy => (hreg y).mp hy.1))
  refine (S.eqOn_of_fullSlice_test_integrals (μ := ν) (χ := 1) htop hs hW hcontΨ hcontΘ ?_) hxW
  intro b hb
  let f := extendIdentityComponentByZero b.val
  let F := R.extendZeroGroupIdentityComponentTest hI hχ b
  have hf0 : ∀ g ∉ H, f g = 0 := fun _ hg => extendIdentityComponentByZero_of_notMem b.val hg
  have hF (g : R.zeroGroup) : F.val (g : G) = f g :=
    congrFun (R.extendTestFunction_restrict hI χ f) g
  obtain ⟨T, hT, htr, hTint⟩ := hΘ.2.2 F.val F.property
  have hTrep : ∀ y : δ.Space, Integrable (fun g : R.zeroGroup => f g • ρ.action g y) μ ∧
      T y = ∫ g : R.zeroGroup, f g • ρ.action g y ∂μ := by
    intro y
    have hy := hTint y
    simp only [hF] at hy
    exact hy
  have hqtr (q : R.zeroGroup ⧸ H) :
      Integrable (fun y : H => f (r q * (y : R.zeroGroup) * (r q)⁻¹) * θ y) μH ∧
      ∃ U : C →L[ℂ] C,
        operatorTrace U = (∫ y : H, f (r q * (y : R.zeroGroup) * (r q)⁻¹) * θ y ∂μH) ∧
        ∀ v : C, U v = ∫ y : H, f (r q * (y : R.zeroGroup) * (r q)⁻¹) • σ.action y v ∂μH := by
    let bq := b.val ∘ a q
    have hbq (y : H) : f (r q * (y : R.zeroGroup) * (r q)⁻¹) = bq y :=
      extendIdentityComponentByZero_coe b.val (a q y)
    let t := R.zeroGroupIdentityComponentConjugateTest hI (r q) b
    have ht : tsupport t.val ⊆ U q := by
      change tsupport (b.val ∘ a q) ⊆ U q
      rw [tsupport_comp_eq_preimage b.val (a q)]
      intro y hy
      have h := mem_iInter.mp (hb hy).2 q
      simpa only [mem_preimage, Homeomorph.symm_apply_apply] using h
    obtain ⟨hi, U, _, hu, huint⟩ := htrace q t ht
    simp only [hbq]
    refine ⟨(hνmap.integrable_comp_emb hme).mp hi, U, hu.trans ?_, fun v => (huint v).2.trans ?_⟩
    · exact hνmap.integral_comp hme (fun y : H => bq y * θ y)
    · exact hνmap.integral_comp hme (fun y : H => bq y • σ.action y v)
  have htrH : operatorTrace T = ∫ y : H, b.val y * Θ (y : R.zeroGroup) ∂μH := by
    calc
      operatorTrace T = ∫ g : R.zeroGroup, f g * Θ g ∂μ := by simpa only [hF] using htr
      _ = ∫ g in (H : Set R.zeroGroup), f g * Θ g ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by rw [hf0 g hg, zero_mul]).symm
      _ = _ := by
        rw [← integral_subtype_comap hH.measurableSet]
        simp only [f, extendIdentityComponentByZero_coe]
        rfl
  have hcomp := (integral_normalSubgroupCharacterSum_eq_traceSum H hH.measurableSet μ
    ρ.action σ.action C.subtypeL p hpi (fun _ _ => rfl) θ r f hf0 T hTrep hqtr).trans (hsum T hT)
  change (∫ y : H, f y * Ψ y ∂μH) = c * operatorTrace T at hcomp
  rw [htrH, ← integral_const_mul] at hcomp
  simp only [f, extendIdentityComponentByZero_coe, mul_left_comm c] at hcomp
  refine ⟨(hνmap.integrable_comp_emb hme (g := fun y : H => b.val y * Ψ y)).mpr ?_,
    (hνmap.integrable_comp_emb hme (g := fun y : H => b.val y * (c * Θ y))).mpr ?_,
    (hνmap.integral_comp hme (fun y : H => b.val y * Ψ y)).trans
      (hcomp.trans (hνmap.integral_comp hme (fun y : H => b.val y * (c * Θ y))).symm)⟩
  · simp only [Ψ, normalSubgroupCharacterSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
    apply integrable_finsetSum
    intro q _
    have hpres := measurePreserving_normalSubgroupConjugation H hH.measurableSet μ (r q)
    refine (hpres.integrable_comp_emb (a q).isOpenEmbedding.measurableEmbedding
      (g := fun y : H => b.val y * θ ((a q).symm y))).mp ?_
    change Integrable (fun y : H => b.val (a q y) * θ ((a q).symm (a q y))) μH
    have hfq (y : H) : f (r q * (y : R.zeroGroup) * (r q)⁻¹) = b.val (a q y) :=
      extendIdentityComponentByZero_coe b.val (a q y)
    simpa only [hfq, Homeomorph.symm_apply_apply] using (hqtr q).1
  · have hi : IntegrableOn (fun g : R.zeroGroup => f g * Θ g) H μ := by
      have h := (hΘ.2.1 F.val F.property).integrableOn (s := (H : Set R.zeroGroup))
      simpa only [hF] using h
    have hiH := (integrableOn_iff_comap_subtypeVal hH.measurableSet).mp hi
    change Integrable (fun y : H => f y * Θ y) μH at hiH
    have hiH' := hiH.const_mul c
    simpa only [f, extendIdentityComponentByZero_coe, mul_left_comm c] using hiH'

end Langlands.RealReductive.RealReductiveGroup
