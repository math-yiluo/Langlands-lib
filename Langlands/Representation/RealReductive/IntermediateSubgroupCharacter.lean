import Langlands.Representation.RealReductive.IntermediateSubgroupTrace
import Langlands.Representation.RealReductive.IdentityComponentLocalTraceComparison
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.FullSliceCharacterConjugation
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.SphericalXiReflection

/-! # Character of finite-index induction on the regular identity component -/

noncomputable section
open Function Langlands.Analysis.OperatorIdeals Langlands.Archimedean MeasureTheory
  MeasureTheory.Measure Set TopologicalSpace
open scoped ContDiff Manifold
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => RealReductiveGroup.identityComponent R
attribute [local instance] connectedComponentNormal

private theorem component_full_slice (hs : R.lieSplitComponent = ⊥) :
    (D).zeroGroup = ⊤ ∧ (D).lieSplitComponent = ⊥ := by
  have h : (D).lieSplitComponent = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [R.finrank_identityComponent_lieSplitComponent, hs, finrank_bot]
  refine ⟨eq_top_iff.mpr fun g _ =>
    (D).connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot h ?_, h⟩
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  change g ∈ connectedComponent (1 : H)
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of an identity-component test under ambient conjugation. -/
def componentConjugateTest (hs : R.lieSplitComponent = ⊥) (a : G) :
    TestFunction D 1 →ₗ[ℂ] TestFunction D 1 where
  toFun f := by
    let := moduleNormedRing A
    let := moduleNormedAlgebra A
    let := R.expChartedSpace
    let := R.lieGroup ∞
    let := (D).expChartedSpace
    let b := normalSubgroupConjugation H a
    obtain ⟨h₀, hs'⟩ := R.component_full_slice hs
    have htest := ((D).mem_testFunction_of_fullSlice h₀ hs').mp f.property
    let F := extendIdentityComponentByZero f.val
    have hF : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ F :=
      R.contMDiff_extendIdentityComponentByZero htest.1
    refine ⟨f.val ∘ b, ((D).mem_testFunction_of_fullSlice h₀ hs').mpr
      ⟨?_, htest.2.comp_homeomorph b⟩⟩
    have he (y : H) : F (a * (y : G) * a⁻¹) = f.val (b y) :=
      extendIdentityComponentByZero_coe f.val (b y)
    rw [show f.val ∘ b = _ from (funext he).symm]
    exact R.contMDiff_restrict_identityComponent
      (hF.comp ((contMDiff_const.mul contMDiff_id).mul contMDiff_const))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [MeasurableSpace G] [BorelSpace G]

/-- Restrict Haar measure transported from the full slice to the identity component
and then pull it back to its norm-one subgroup. -/
def componentSliceMeasure (h₀ : R.zeroGroup = ⊤) (μ : Measure R.zeroGroup) :
    Measure (D).zeroGroup :=
  ((μ.map (R.fullSliceEquiv h₀)).comap (Subgroup.subtype H)).comap (D).zeroGroup.subtype

theorem isHaarMeasure_componentSliceMeasure (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    (R.componentSliceMeasure h₀ μ).IsHaarMeasure := by
  let := R.secondCountableTopology
  let m := μ.map (R.fullSliceEquiv h₀)
  let : IsHaarMeasure m := (R.fullSliceEquiv h₀).isHaarMeasure_map μ
  let : IsHaarMeasure (m.comap (Subgroup.subtype H)) := Measure.IsHaarMeasure.comap
    (f := Subgroup.subtype H) (mH := inferInstance) m
    R.isOpen_connectedComponentOfOne.isOpenEmbedding_subtypeVal
  exact Measure.IsHaarMeasure.comap (f := (D).zeroGroup.subtype) (mH := inferInstance)
    (m.comap (Subgroup.subtype H))
    ((D).fullSliceEquiv (R.component_full_slice hs).1).toHomeomorph.isOpenEmbedding

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- On the regular identity component, the character of a finite-index induction
is the sum of translates of a local trace density for the inducing action restricted
to the component. The indexing set is the quotient by the inducing subgroup. -/
theorem fullSliceCharacter_eq_intermediateSubgroupCharacterSum
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {δ : HilbertRepresentation.{v,w} G} {χ : R.splitComponent →* ℂˣ}
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction δ χ μ Θ)
    (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)] (hle : H ≤ U)
    (σ : HilbertRepresentation.{v,i} H) (π : U →* (σ.Space →L[ℂ] σ.Space))
    (hσ : ∀ h : H, π (Subgroup.inclusion hle h) = σ.action h)
    (L : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => σ.Space))
    (hL : ∀ (g : G) x, L (δ.action g x) = finiteIndexInducedAction U π g (L x))
    (θ : H → ℂ) (hθ : IsLocalRegularTraceDensity (R := D) σ 1 (R.componentSliceMeasure h₀ μ) θ)
    (r : G ⧸ U → G) (hr : ∀ q, QuotientGroup.mk (r q) = q) :
    ∀ x : H, R.IsRegular x.val →
      Θ ((R.fullSliceEquiv h₀).symm x.val) = intermediateSubgroupCharacterSum H U r θ x := by
  classical
  let := R.t2Space
  let := R.secondCountableTopology
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  let := (D).expChartedSpace
  let S := D
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let μH := m.comap (Subgroup.subtype H)
  let ν := R.componentSliceMeasure h₀ μ
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let : IsMulRightInvariant m := R.isMulRightInvariant_haar m
  let : ν.IsHaarMeasure := R.isHaarMeasure_componentSliceMeasure h₀ hs μ
  let hH := R.isOpen_connectedComponentOfOne
  obtain ⟨htop,hs'⟩ := R.component_full_slice hs
  have hme : MeasurableEmbedding (Subtype.val : S.zeroGroup → H) :=
    (S.fullSliceEquiv htop).toHomeomorph.measurableEmbedding
  have hνmap : MeasurePreserving (Subtype.val : S.zeroGroup → H) ν μH := by
    refine ⟨hme.measurable, ?_⟩
    change (μH.comap (Subtype.val : S.zeroGroup → H)).map Subtype.val = μH
    rw [hme.map_comap, Subtype.range_coe, htop, Subgroup.coe_top, Measure.restrict_univ]
  have hm : MeasurePreserving e μ m := ⟨e.continuous.measurable, rfl⟩
  have he := e.toHomeomorph.measurableEmbedding
  let a (q : G ⧸ U) := normalSubgroupConjugation H (r q)
  let Ψ := intermediateSubgroupCharacterSum H U r θ
  let Φ : G → ℂ := Θ ∘ e.symm
  have hreg (y : H) : S.IsRegular y ↔ R.IsRegular y.val := R.isRegular_identityComponent_iff y
  have hregconj (q : G ⧸ U) {y : H} (hy : S.IsRegular y) : S.IsRegular ((a q).symm y) := by
    apply (hreg _).mpr
    simpa only [a, normalSubgroupConjugation_symm_coe, inv_inv] using
      (R.isRegular_mul_mul_inv_iff (r q)⁻¹ y.val).mpr ((hreg y).mp hy)
  intro x hx
  symm
  have hxS := (hreg x).mpr hx
  choose V hxV _ htrace using fun q => hθ.2 ((a q).symm x) (hregconj q hxS)
  let W : Set H := S.regularSet ∩ ⋂ q, (a q).symm ⁻¹' (V q : Set H)
  have hW : IsOpen W := S.isOpen_regularSet.inter
    (isOpen_iInter_of_finite fun q => (V q).isOpen.preimage (a q).symm.continuous)
  have hxW : x ∈ W := ⟨hxS, mem_iInter.mpr hxV⟩
  have hcontΨ : ContinuousOn Ψ W := by
    rw [show Ψ = (fun y : H => ∑ q, θ ((a q).symm y)) from
      funext fun _ => finsum_eq_sum_of_fintype _]
    refine continuousOn_finsetSum _ fun q _ => hθ.1.comp (a q).symm.continuous.continuousOn ?_
    exact fun y (hy : y ∈ W) => hregconj q hy.1
  have hcontΦ : ContinuousOn (fun y : H => Φ y) W :=
    hΘ.1.comp (e.symm.continuous.comp continuous_subtype_val).continuousOn
      (fun y hy => (hreg y).mp hy.1)
  refine (S.eqOn_of_fullSlice_test_integrals (μ := ν) (χ := 1) htop hs' hW hcontΨ hcontΦ ?_) hxW
  intro b hb
  let f := extendIdentityComponentByZero b.val
  have hf0 : ∀ g ∉ H, f g = 0 := fun _ hg => extendIdentityComponentByZero_of_notMem b.val hg
  have hf : f ∈ TestFunction R χ := by
    have hb' := (S.mem_testFunction_of_fullSlice htop hs').mp b.property
    exact (R.mem_testFunction_of_fullSlice h₀ hs).mpr
      ⟨R.contMDiff_extendIdentityComponentByZero hb'.1, hasCompactSupport_extendIdentityComponentByZero hb'.2⟩
  let ρ := finiteIndexInducedAction U π
  obtain ⟨T, hT, htr, hTint⟩ := HasTraceOn.of_linearIsometryEquiv (π' := ρ) L hL (hΘ.2.2 f hf)
  have hTrep : ∀ y : PiLp 2 (fun _ : G ⧸ U => σ.Space), Integrable (fun g : G => f g • ρ g y) m ∧
      T y = ∫ g : G, f g • ρ g y ∂m := by
    intro y
    exact ⟨(hm.integrable_comp_emb he).mp (hTint y).1,
      (hTint y).2.trans (hm.integral_comp he (fun g : G => f g • ρ g y))⟩
  have hqtr (q : G ⧸ U) :
      Integrable (fun y : H => f (r q * (y : G) * (r q)⁻¹) * θ y) μH ∧
      ∃ B : σ.Space →L[ℂ] σ.Space,
        operatorTrace B = (∫ y : H, f (r q * (y : G) * (r q)⁻¹) * θ y ∂μH) ∧
        ∀ v : σ.Space, B v = ∫ y : H, f (r q * (y : G) * (r q)⁻¹) • σ.action y v ∂μH := by
    let bq := b.val ∘ a q
    have hbq (y : H) : f (r q * (y : G) * (r q)⁻¹) = bq y :=
      extendIdentityComponentByZero_coe b.val (a q y)
    let t := R.componentConjugateTest hs (r q) b
    have ht : tsupport t.val ⊆ V q := by
      change tsupport (b.val ∘ a q) ⊆ V q
      rw [tsupport_comp_eq_preimage b.val (a q)]
      intro y hy
      have h := mem_iInter.mp (hb hy).2 q
      simpa only [mem_preimage, Homeomorph.symm_apply_apply] using h
    obtain ⟨hi, B, _, hu, huint⟩ := htrace q t ht
    simp only [hbq]
    refine ⟨(hνmap.integrable_comp_emb hme).mp hi, B, hu.trans ?_, fun v => (huint v).2.trans ?_⟩
    · exact hνmap.integral_comp hme (fun y : H => bq y * θ y)
    · exact hνmap.integral_comp hme (fun y : H => bq y • σ.action y v)
  have hΦ (g : R.zeroGroup) : Φ (e g) = Θ g := congrArg Θ (e.symm_apply_apply g)
  have htrH : operatorTrace T = ∫ y : H, b.val y * Φ y ∂μH := by
    calc
      operatorTrace T = ∫ g : G, f g * Φ g ∂m := by
        rw [← hm.integral_comp he]
        simp only [hΦ]
        exact htr
      _ = ∫ g in (H : Set G), f g * Φ g ∂m :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by rw [hf0 g hg, zero_mul]).symm
      _ = _ := by
        rw [← integral_subtype_comap hH.measurableSet]
        simp only [f, extendIdentityComponentByZero_coe]
        rfl
  obtain ⟨hi,hcomp⟩ := integral_intermediateSubgroupCharacterSum H U π hle hH.measurableSet m
    σ.action hσ θ r hr f hf0 T hT hTrep hqtr
  change (∫ y : H, f y * Ψ y ∂μH) = operatorTrace T at hcomp
  rw [htrH] at hcomp
  simp only [f, extendIdentityComponentByZero_coe] at hi hcomp
  refine ⟨(hνmap.integrable_comp_emb hme (g := fun y : H => b.val y * Ψ y)).mpr hi,
    (hνmap.integrable_comp_emb hme (g := fun y : H => b.val y * Φ y)).mpr ?_,
    (hνmap.integral_comp hme (fun y : H => b.val y * Ψ y)).trans
      (hcomp.trans (hνmap.integral_comp hme (fun y : H => b.val y * Φ y)).symm)⟩
  have hiG : Integrable (fun g : G => f g * Φ g) m := by
    apply (hm.integrable_comp_emb he).mp
    change Integrable (fun g : R.zeroGroup => f (e g) * Φ (e g)) μ
    simp only [hΦ]
    exact hΘ.2.1 f hf
  have hiH := (integrableOn_iff_comap_subtypeVal hH.measurableSet).mp hiG.integrableOn
  change Integrable (fun y : H => f y * Φ y) μH at hiH
  simpa only [f, extendIdentityComponentByZero_coe] using hiH

end Langlands.RealReductive.RealReductiveGroup
