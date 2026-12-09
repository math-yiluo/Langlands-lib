import Langlands.Representation.RealReductive.SplitAverageTraceStatement
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Analysis.CompactWeightedParameterIntegralProof
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Split averaging and trace transfer -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set Topology
open Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped Manifold ContDiff Pointwise NNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace

private theorem smooth_globalTest (f : GlobalTestFunction R) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f.val := f.property.1

private theorem compact_globalTest (f : GlobalTestFunction R) : HasCompactSupport f.val :=
  f.property.2

private theorem split_commute (hcentral : R.splitComponent ≤ Subgroup.center G)
    (a : R.splitComponent) (g : G) : (a : G) * g = g * (a : G) :=
  ((Subgroup.mem_center_iff.mp (hcentral a.property)) g).symm

private theorem smooth_exp :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp := by
  let := moduleNormedRing_completeSpace 𝔸
  let := R.rangeChartedSpace
  exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG

private def splitExp (X : R.lieSplitComponent) : R.splitComponent :=
  ⟨R.exp X.val, R.exp_mem_splitComponent X.property⟩

private theorem splitExp_surjective : Surjective (splitExp (R := R)) := by
  intro a
  obtain ⟨X, hX, he⟩ := R.mem_splitComponent.mp a.property
  exact ⟨⟨X, hX⟩, Subtype.ext he⟩

private theorem splitExp_continuous : Continuous (splitExp (R := R)) :=
  (smooth_exp.continuous.comp continuous_subtype_val).subtype_mk _

private theorem exists_splitCoordinate :
    ∃ q : G → R.lieSplitComponent, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieSplitComponent) ∞ q ∧
      q 1 = 0 ∧ ∀ (g : G) (X : R.lieSplitComponent), q (g * (splitExp X : G)) = q g + X := by
  let := R.compactChartedSpace
  obtain ⟨D, hD⟩ := (cartanDecomposition 𝔸 G R).2
  let i : R.lieSplitComponent →ₗ[ℝ] R.pSpace := Submodule.inclusion inf_le_left
  have hi : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _)
  let p := i.leftInverse
  let q (g : G) := p (D.symm g).2
  refine ⟨q, ?_, ?_, ?_⟩
  · exact p.toContinuousLinearMap.contDiff.contMDiff.comp (contMDiff_snd.comp D.symm.contMDiff)
  · have hD₁ : D (1, 0) = 1 := by simp [hD]
    rw [← hD₁]
    change p (D.symm (D (1, 0))).2 = 0
    rw [D.symm_apply_apply, map_zero]
  · intro g X
    obtain ⟨⟨k, Y⟩, rfl⟩ := D.surjective g
    have hDmul : D (k, Y) * (splitExp X : G) = D (k, Y + i X) := by
      simp only [hD, RealReductiveGroup.cartanMap_apply]
      change (k : G) * R.exp Y.val * R.exp X.val = (k : G) * R.exp (Y.val + X.val)
      rw [R.exp_add_of_commute (R.commute_of_mem_lieSplitComponent X.property Y.val).symm,
        mul_assoc]
    change p (D.symm (D (k, Y) * (splitExp X : G))).2 = p (D.symm (D (k, Y))).2 + X
    rw [hDmul, D.symm_apply_apply, D.symm_apply_apply]
    change p (Y + i X) = p Y + X
    rw [map_add, i.leftInverse_apply_of_inj hi]

variable {q : G → R.lieSplitComponent}

private theorem splitExp_splitCoordinate (hq₀ : q 1 = 0)
    (hq_add : ∀ (g : G) (X : R.lieSplitComponent), q (g * (splitExp X : G)) = q g + X)
    (a : R.splitComponent) : splitExp (q (a : G)) = a := by
  obtain ⟨X, rfl⟩ := splitExp_surjective a
  simpa only [one_mul, hq₀, zero_add] using congrArg splitExp (hq_add 1 X)

private theorem isClosed_splitComponent [T2Space G] (hq : Continuous q)
    (hinv : ∀ a : R.splitComponent, splitExp (q (a : G)) = a) :
    IsClosed (R.splitComponent : Set G) := by
  convert isClosed_eq (smooth_exp.continuous.comp (continuous_subtype_val.comp hq)) continuous_id
    using 1
  ext g
  change g ∈ R.splitComponent ↔ R.exp (q g).val = g
  exact ⟨fun h => congrArg Subtype.val (hinv ⟨g, h⟩),
    fun h => h ▸ (splitExp (q g)).property⟩

section Measure

variable [MeasurableSpace R.splitComponent] (μA : Measure R.splitComponent)

private theorem splitAverage_covariant [BorelSpace R.splitComponent] [μA.IsHaarMeasure]
    (hcentral : R.splitComponent ≤ Subgroup.center G) (χ : R.splitComponent →* ℂˣ)
    (f : GlobalTestFunction R) (a : R.splitComponent) (g : G) :
    splitAverage χ μA f ((a : G) * g) = (χ a : ℂ) * splitAverage χ μA f g := by
  let k (b : R.splitComponent) := f.val ((b : G) * g) * ((χ b)⁻¹ : ℂˣ)
  unfold splitAverage
  calc
    _ = ∫ b : R.splitComponent, (χ a : ℂ) * k (a * b) ∂μA := by
      apply integral_congr_ae (ae_of_all _ fun b => ?_)
      rw [← mul_assoc, split_commute hcentral b (a : G)]
      simp only [k, Subgroup.coe_mul, map_mul, mul_inv_rev, Units.val_mul]
      have hc : (χ a : ℂ) * ((χ a)⁻¹ : ℂˣ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        _ = (f.val ((a : G) * (b : G) * g) * ((χ b)⁻¹ : ℂˣ)) *
            ((χ a : ℂ) * ((χ a)⁻¹ : ℂˣ)) := by rw [hc, mul_one]
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, integral_mul_left_eq_self k a]

variable (e : (R.zeroGroup × R.splitComponent) ≃ₜ* G)
  (he : ∀ p : R.zeroGroup × R.splitComponent, e p = (p.1 : G) * (p.2 : G))
  (hcentral : R.splitComponent ≤ Subgroup.center G)
  (χ : R.splitComponent →* ℂˣ) (f : GlobalTestFunction R)

include e he hcentral in
private theorem compact_splitAverage [T2Space G] :
    HasCompactSupport (fun h : R.zeroGroup => splitAverage χ μA f (h : G)) := by
  let K := (Prod.fst ∘ e.symm) '' tsupport f.val
  have hK : IsCompact K :=
    (compact_globalTest f).image (continuous_fst.comp e.symm.continuous)
  refine HasCompactSupport.intro hK (fun h hh => ?_)
  unfold splitAverage
  have hz (a : R.splitComponent) : f.val ((a : G) * (h : G)) = 0 := by
    by_contra hn
    have hs : e (h, a) ∈ tsupport f.val := by
      rw [he, ← split_commute hcentral a (h : G)]
      exact subset_tsupport _ hn
    exact hh ⟨e (h, a), hs, by simp⟩
  simp [hz]

private theorem smooth_splitAverage [T2Space G] [BorelSpace R.splitComponent] [μA.IsHaarMeasure]
    (hχ : Continuous χ) (hq : Continuous q)
    (hinv : ∀ a : R.splitComponent, splitExp (q (a : G)) = a) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (splitAverage χ μA f) := by
  let := R.lieGroup ∞
  intro g₀
  let c := chartAt R.lieAlgebra g₀
  let V := Metric.ball (c g₀) 1
  let C := Metric.closedBall (c g₀) 1
  let param (y : R.lieAlgebra) := g₀ * R.exp y
  have hparam : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ param :=
    contMDiff_const.mul smooth_exp
  -- The same compact set of integration suffices throughout the chart ball.
  let K : Set R.splitComponent := Subtype.val ⁻¹' (tsupport f.val * (param '' C)⁻¹)
  have hK : IsCompact K :=
    (isClosed_splitComponent hq hinv).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((compact_globalTest f).mul (((isCompact_closedBall _ _).image hparam.continuous).inv))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let κ : Measure K := μA.comap Subtype.val
  let : IsFiniteMeasure κ := ⟨by
    change (μA.comap (Subtype.val : K → R.splitComponent)) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply, image_univ,
      Subtype.range_coe]
    exact hK.measure_lt_top⟩
  let j : C(K, R.lieSplitComponent) :=
    ⟨fun a => q (a.val : G), hq.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let weight : C(K, ℂ) :=
    ⟨fun a => ↑((χ a.val)⁻¹), Units.continuous_val.comp (hχ.comp continuous_subtype_val).inv⟩
  let kernel (p : R.lieAlgebra × R.lieSplitComponent) := f.val (R.exp p.2.val * param p.1)
  have hkernel : ContDiff ℝ ∞ kernel := by
    have hsplit : ContDiff ℝ ∞ (fun p : R.lieAlgebra × R.lieSplitComponent => p.2.val) :=
      R.lieSplitComponent.subtypeL.contDiff.comp contDiff_snd
    exact ((smooth_globalTest f).comp
      ((smooth_exp.comp hsplit.contMDiff).mul (hparam.comp contDiff_fst.contMDiff))).contDiff
  let J (y : R.lieAlgebra) := ∫ a, kernel (y, j a) • weight a ∂κ
  have hJ : ContDiff ℝ ∞ J := by
    apply contDiffOn_univ.mp
    exact (Langlands.Analysis.compactWeightedParameterIntegral K R.lieAlgebra R.lieSplitComponent ℂ
      κ weight j univ isOpen_univ univ isOpen_univ (fun _ => mem_univ _) kernel
      hkernel.contDiffOn).2
  have hJ_eq (y : R.lieAlgebra) (hy : y ∈ V) : J y = splitAverage χ μA f (param y) := by
    let integrand (a : R.splitComponent) := f.val ((a : G) * param y) * ((χ a)⁻¹ : ℂˣ)
    calc
      J y = ∫ a : K, integrand a.val ∂κ := by
        apply integral_congr_ae (ae_of_all _ fun a => ?_)
        have hval : R.exp (q (a.val : G)).val = (a.val : G) :=
          congrArg Subtype.val (hinv a.val)
        change f.val (R.exp (q (a.val : G)).val * param y) * _ = _
        rw [hval]
        rfl
      _ = ∫ a in K, integrand a ∂μA := integral_subtype_comap hK.measurableSet integrand
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro a ha
        suffices f.val ((a : G) * param y) = 0 by simp [integrand, this]
        by_contra hn
        apply ha
        change (a : G) ∈ tsupport f.val * (param '' C)⁻¹
        refine ⟨(a : G) * param y, subset_tsupport _ hn, (param y)⁻¹, ?_, by simp⟩
        simp only [Set.mem_inv, inv_inv]
        exact ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hsource : c.source ∈ 𝓝 g₀ := c.open_source.mem_nhds (mem_chart_source _ _)
  have hc : ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ c g₀ :=
    contMDiffOn_chart.contMDiffAt hsource
  apply (hJ.contMDiff.contMDiffAt.comp g₀ hc).congr_of_eventuallyEq
  filter_upwards [hsource, hc.continuousAt (Metric.ball_mem_nhds (c g₀) zero_lt_one)]
    with g hg hcg
  change splitAverage χ μA f g = J (c g)
  rw [hJ_eq (c g) hcg]
  have hparam_chart : param (c g) = g := by
    change g₀ * R.exp (c g) = g
    rw [← R.expChart_symm_apply]
    exact c.left_inv hg
  rw [hparam_chart]

include e he hcentral in
private theorem splitAverage_surjective [T2Space G] [BorelSpace R.splitComponent] [μA.IsHaarMeasure]
    (hq : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieSplitComponent) ∞ q) (hq₀ : q 1 = 0)
    (hq_add : ∀ (g : G) (X : R.lieSplitComponent), q (g * (splitExp X : G)) = q g + X)
    (hinv : ∀ a : R.splitComponent, splitExp (q (a : G)) = a) (F : TestFunction R χ) :
    ∃ f : GlobalTestFunction R, splitAverage χ μA f = F.val := by
  have hq_mul (g : G) (a : R.splitComponent) : q (g * (a : G)) = q g + q (a : G) := by
    simpa only [hinv] using hq_add g (q (a : G))
  obtain ⟨hF, hFcompact, hFcov⟩ := (mem_testFunction R).mp F.property
  let b : ContDiffBump (0 : R.lieSplitComponent) := ⟨1, 2, zero_lt_one, by norm_num⟩
  let cutoff (g : G) := b (q g)
  let m := ∫ a : R.splitComponent, cutoff (a : G) ∂μA
  have hbcompact : HasCompactSupport (fun a : R.splitComponent => cutoff (a : G)) := by
    refine HasCompactSupport.intro (b.hasCompactSupport.image splitExp_continuous) ?_
    intro a ha
    by_contra hn
    exact ha ⟨q (a : G), subset_tsupport _ hn, hinv a⟩
  have hb₁ : cutoff ((1 : R.splitComponent) : G) ≠ 0 := by
    change b (q 1) ≠ 0
    rw [hq₀, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    exact one_ne_zero
  have hm : 0 < m :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (b.continuous.comp (hq.continuous.comp continuous_subtype_val)) hbcompact
      (fun _ => b.nonneg) hb₁
  let f (g : G) := ((cutoff g / m : ℝ) : ℂ) * F.val g
  have hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f := by
    have hmul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) := contDiff_mul
    have hcut : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun g => ((cutoff g / m : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp ((b.contDiff.div_const m).contMDiff.comp hq)
    exact hmul.contMDiff.comp (hcut.prodMk_space hF)
  let K := tsupport (fun h : R.zeroGroup => F.val (h : G))
  let B := tsupport (⇑b) - (fun h : R.zeroGroup => q (h : G)) '' K
  let L := e '' (K ×ˢ (splitExp '' B))
  have hB : IsCompact B := by
    change IsCompact (Set.image2 (· - ·) (tsupport (⇑b)) ((fun h : R.zeroGroup => q (h : G)) '' K))
    rw [← Set.image_prod]
    exact (b.hasCompactSupport.prod
      (hFcompact.image (hq.continuous.comp continuous_subtype_val))).image
      (continuous_fst.sub continuous_snd)
  have hL : IsCompact L := (hFcompact.prod (hB.image splitExp_continuous)).image e.continuous
  have hfcompact : HasCompactSupport f := by
    refine HasCompactSupport.intro hL ?_
    intro g hg
    by_contra hn
    obtain ⟨⟨h, a⟩, rfl⟩ := e.surjective g
    have hga : e (h, a) = (a : G) * (h : G) := by rw [he, ← split_commute hcentral a (h : G)]
    have hnF : F.val (h : G) ≠ 0 := by
      intro hz
      apply hn
      simp only [f, hga, hFcov, hz, mul_zero]
    have hK : h ∈ K := subset_tsupport _ hnF
    have hnB : b (q (e (h, a))) ≠ 0 := by
      intro hz
      apply hn
      simp [f, cutoff, hz]
    apply hg
    refine ⟨(h, a), ⟨hK, q (a : G), ?_, hinv a⟩, rfl⟩
    refine ⟨q (e (h, a)), subset_tsupport _ hnB, q (h : G), ⟨h, hK, rfl⟩, ?_⟩
    rw [he, hq_mul]
    exact add_sub_cancel_left (q (h : G)) (q (a : G))
  refine ⟨⟨f, hf, hfcompact⟩, ?_⟩
  funext g
  have hm_eq : (∫ a : R.splitComponent, cutoff ((a : G) * g) ∂μA) = m := by
    let a₀ := splitExp (q g)
    calc
      _ = ∫ a : R.splitComponent, cutoff ((a₀ * a : R.splitComponent) : G) ∂μA := by
        apply integral_congr_ae (ae_of_all _ fun a => ?_)
        change b (q ((a : G) * g)) = b (q ((a₀ : G) * (a : G)))
        rw [split_commute hcentral a g, split_commute hcentral a₀ (a : G), hq_mul g a]
        change b (q g + q (a : G)) = b (q ((a : G) * (splitExp (q g) : G)))
        rw [hq_add, add_comm]
      _ = m := integral_mul_left_eq_self (fun a : R.splitComponent => cutoff (a : G)) a₀
  unfold splitAverage
  calc
    _ = ∫ a : R.splitComponent, ((cutoff ((a : G) * g) / m : ℝ) : ℂ) * F.val g ∂μA := by
      apply integral_congr_ae (ae_of_all _ fun a => ?_)
      change (((cutoff ((a : G) * g) / m : ℝ) : ℂ) * F.val ((a : G) * g)) *
        ((χ a)⁻¹ : ℂˣ) = _
      rw [hFcov]
      have hχinv : (χ a : ℂ) * ((χ a)⁻¹ : ℂˣ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        _ = (((cutoff ((a : G) * g) / m : ℝ) : ℂ) * F.val g) *
            ((χ a : ℂ) * ((χ a)⁻¹ : ℂˣ)) := by ring
        _ = _ := by rw [hχinv, mul_one]
    _ = _ := by
      rw [integral_mul_const, integral_complex_ofReal, integral_div, hm_eq, div_self hm.ne']
      simp

variable [MeasurableSpace G] [MeasurableSpace R.zeroGroup] (μ₀ : Measure R.zeroGroup)

include he in
private theorem splitProductMeasure_eq_map :
    splitProductMeasure μ₀ μA = (μ₀.prod μA).map e := by
  unfold splitProductMeasure
  congr 1
  exact funext fun p => (he p).symm

variable [BorelSpace G] [BorelSpace R.zeroGroup] [BorelSpace R.splitComponent]
  [SecondCountableTopology R.splitComponent]
  [SigmaCompactSpace R.zeroGroup] [SigmaCompactSpace R.splitComponent]
  [μ₀.IsHaarMeasure] [μA.IsHaarMeasure]

omit [SigmaCompactSpace R.zeroGroup] in
include e he in
private theorem splitProductMeasure_isHaarMeasure : (splitProductMeasure μ₀ μA).IsHaarMeasure := by
  rw [splitProductMeasure_eq_map μA e he μ₀]
  exact e.isHaarMeasure_map _

omit [IsTopologicalGroup G] in
private theorem hasGlobalTrace_iff_fullIntegral
    (π : HilbertRepresentation.{v, w} G) (μ : Measure G) (f : G → ℂ) (c : ℂ) :
    HasGlobalTrace π μ f c ↔ ∃ T : π.Space →L[ℂ] π.Space,
      IsTraceClass T ∧ operatorTrace T = c ∧
      ∀ x : π.Space, Integrable (fun g : G => f g • π.action g x) μ ∧
        T x = ∫ g : G, f g • π.action g x ∂μ := by
  let ι : (⊤ : Subgroup G) → G := Subtype.val
  have hs : MeasurableSet ((⊤ : Subgroup G) : Set G) := MeasurableSet.univ
  have hi : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hs
  have hμ : (μ.comap ι).map ι = μ := by
    have hι : range ι = univ := eq_univ_of_forall (fun g => ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩)
    rw [hi.map_comap, hι, restrict_univ]
  unfold HasGlobalTrace HasTraceOn HasIntegratedOperator
  have hIntegrable (x : π.Space) := hi.integrable_map_iff (μ := μ.comap ι)
    (g := fun g : G => f g • π.action g x)
  have hIntegral (x : π.Space) :=
    hi.integral_map (μ := μ.comap ι) (fun g : G => f g • π.action g x)
  simp only [hμ] at hIntegrable hIntegral
  simp only [hIntegrable, hIntegral, comp_def, ι]

variable (havg : splitAverage χ μA f ∈ TestFunction R χ)
  (π : HilbertRepresentation.{v, w} G) (hπ : HasSplitCharacter R π χ⁻¹)

include e he hcentral havg hπ in
private theorem hasGlobalTrace_splitAverage (c : ℂ) :
    HasGlobalTrace π (splitProductMeasure μ₀ μA) f c ↔
      HasTraceOn π.action R.zeroGroup μ₀ (splitAverage χ μA f) c := by
  let : (splitProductMeasure μ₀ μA).IsHaarMeasure := splitProductMeasure_isHaarMeasure μA e he μ₀
  let Φ (x : π.Space) (g : G) := f.val g • π.action g x
  have hΦ (x : π.Space) : Integrable (Φ x) (splitProductMeasure μ₀ μA) :=
    ((smooth_globalTest f).continuous.smul
      (π.continuous_action.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (compact_globalTest f).smul_right
  have hm : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hint (x : π.Space) :
      ∫ g : G, Φ x g ∂splitProductMeasure μ₀ μA =
        ∫ h : R.zeroGroup, splitAverage χ μA f (h : G) • π.action (h : G) x ∂μ₀ := by
    have hprod : Integrable (Φ x ∘ e) (μ₀.prod μA) := hm.integrable_map_iff.mp
      (splitProductMeasure_eq_map μA e he μ₀ ▸ hΦ x)
    rw [splitProductMeasure_eq_map μA e he μ₀, hm.integral_map]
    change (∫ p, (Φ x ∘ e) p ∂(μ₀.prod μA)) = _
    rw [integral_prod _ hprod]
    apply integral_congr_ae (ae_of_all _ fun h => ?_)
    unfold splitAverage
    rw [← integral_smul_const]
    apply integral_congr_ae (ae_of_all _ fun a => ?_)
    change Φ x (e (h, a)) = _
    rw [he]
    change f.val ((h : G) * (a : G)) • π.action ((h : G) * (a : G)) x = _
    rw [← split_commute hcentral a (h : G), map_mul]
    change f.val ((a : G) * (h : G)) • π.action (a : G) (π.action (h : G) x) = _
    rw [hπ, smul_smul, MonoidHom.inv_apply]
  rw [hasGlobalTrace_iff_fullIntegral]
  let F : TestFunction R χ := ⟨splitAverage χ μA f, havg⟩
  constructor
  · rintro ⟨T, hT, hc, h⟩
    exact ⟨T, hT, hc, fun x => ⟨integrable_testFunction_action π μ₀ F x, (h x).2.trans (hint x)⟩⟩
  · rintro ⟨T, hT, hc, h⟩
    exact ⟨T, hT, hc, fun x => ⟨hΦ x, (h x).2.trans (hint x).symm⟩⟩

omit [IsTopologicalGroup G] in
private theorem hasGlobalTrace_smul (π : HilbertRepresentation.{v, w} G) (μ : Measure G)
    (f : G → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r) :
    HasGlobalTrace π (ENNReal.ofReal r • μ) f ((r : ℂ) * c) ↔ HasGlobalTrace π μ f c := by
  rw [hasGlobalTrace_iff_fullIntegral, hasGlobalTrace_iff_fullIntegral]
  have hz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hμ := ENNReal.ofReal_ne_zero_iff.mpr hr
  have hscale (x : π.Space) :
      ∫ g : G, f g • π.action g x ∂(ENNReal.ofReal r • μ) =
        (r : ℂ) • ∫ g : G, f g • π.action g x ∂μ := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hr.le]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) r _
  constructor
  · rintro ⟨T, hT, hc, h⟩
    refine ⟨(r : ℂ)⁻¹ • T, isTraceClass_smul _ _ hT, ?_, fun x => ⟨?_, ?_⟩⟩
    · rw [operatorTrace_smul _ _ hT, hc, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    · exact (integrable_smul_measure hμ ENNReal.ofReal_ne_top).mp (h x).1
    · rw [_root_.smul_apply, (h x).2, hscale, smul_smul, inv_mul_cancel₀ hz, one_smul]
  · rintro ⟨T, hT, hc, h⟩
    refine ⟨(r : ℂ) • T, isTraceClass_smul _ _ hT, ?_, fun x => ⟨?_, ?_⟩⟩
    · rw [operatorTrace_smul _ _ hT, hc]
    · exact (integrable_smul_measure hμ ENNReal.ofReal_ne_top).mpr (h x).1
    · rw [_root_.smul_apply, (h x).2, hscale]

end Measure

/-- Split averaging is surjective on covariant test functions and transfers the
integrated trace with the stated Haar normalizations. -/
theorem splitAverageTrace : SplitAverageTraceStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hinner _ _ _ _ _ _ μ₀ _ μA _
  dsimp only
  obtain ⟨hcentral, e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hinner).1
  let : T2Space G := R.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : SecondCountableTopology R.splitComponent :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨q, hq, hq₀, hq_add⟩ := exists_splitCoordinate (R := R)
  have hinv := splitExp_splitCoordinate hq₀ hq_add
  let : SigmaCompactSpace R.zeroGroup := R.isClosed_zeroGroup.sigmaCompactSpace
  let : SigmaCompactSpace R.splitComponent :=
    (isClosed_splitComponent hq.continuous hinv).sigmaCompactSpace
  let μG := splitProductMeasure μ₀ μA
  let hμG : μG.IsHaarMeasure := splitProductMeasure_isHaarMeasure μA e he μ₀
  have havg (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ) (f : GlobalTestFunction R) :
      splitAverage χ μA f ∈ TestFunction R χ :=
    (mem_testFunction R).mpr ⟨smooth_splitAverage μA χ f hχ hq.continuous hinv,
      compact_splitAverage μA e he hcentral χ f, splitAverage_covariant μA hcentral χ f⟩
  refine ⟨hμG, ?_, ?_⟩
  · intro χ hχ
    refine ⟨havg χ hχ, splitAverage_surjective μA e he hcentral χ hq hq₀ hq_add hinv, ?_⟩
    intro π hπ f c
    exact hasGlobalTrace_splitAverage μA e he hcentral χ f μ₀ (havg χ hχ f) π hπ c
  · intro νG _
    let r := haarScalarFactor νG μG
    have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr (haarScalarFactor_pos_of_isHaarMeasure νG μG)
    have hνG : νG = ENNReal.ofReal (r : ℝ) • μG := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact isMulLeftInvariant_eq_smul νG μG
    refine ⟨r, hr, hνG, ?_⟩
    intro χ hχ π hπ f c
    rw [hνG]
    exact (hasGlobalTrace_smul π μG f c r hr).trans
      (hasGlobalTrace_splitAverage μA e he hcentral χ f μ₀ (havg χ hχ f) π hπ c)

end Langlands.RealReductive
