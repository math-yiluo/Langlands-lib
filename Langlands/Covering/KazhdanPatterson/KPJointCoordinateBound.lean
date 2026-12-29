import Langlands.Covering.KazhdanPatterson.KPJointFullSupport
import Langlands.Covering.KazhdanPatterson.KPArchJointSmoothModel
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedTensor

/-! # Local Lipschitz bounds in projected archimedean coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open scoped Manifold ContDiff Classical
open Filter Topology
namespace Langlands.KazhdanPatterson.KPArchRadial

variable {X A : Type*} [TopologicalSpace X] [NormedAddCommGroup A]

/-- A local Lipschitz estimate using only the variation of the projected coordinates. -/
def LocallyLipschitzIn (q : X → A) (f : X → ℂ) : Prop :=
  ∀ x, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z : X × X in 𝓝 (x,x),
    ‖f z.1 - f z.2‖ ≤ L * ‖q z.1 - q z.2‖

variable {q : X → A} {f : X → ℂ}

theorem LocallyLipschitzIn.comp {Y : Type*} [TopologicalSpace Y]
    (h : LocallyLipschitzIn q f) {g : Y → X} (hg : Continuous g) :
    LocallyLipschitzIn (q ∘ g) (f ∘ g) := by
  intro y
  obtain ⟨L,hL,he⟩ := h (g y)
  exact ⟨L,hL,((hg.prodMap hg).tendsto (y,y)).eventually he⟩

theorem LocallyLipschitzIn.const_mul (h : LocallyLipschitzIn q f) (c : ℂ) :
    LocallyLipschitzIn q (fun x => c * f x) := by
  intro x
  obtain ⟨L,hL,he⟩ := h x
  refine ⟨‖c‖ * L, mul_nonneg (norm_nonneg _) hL, ?_⟩
  filter_upwards [he] with z hz
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

/-- A single bound works over a compact parameter set for all small perturbations. -/
theorem LocallyLipschitzIn.uniform {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    (h : LocallyLipschitzIn q f) {S : Set Y} (hS : IsCompact S) {b : B}
    {g g' : B × Y → X} (hg : Continuous g) (hg' : Continuous g')
    (heq : ∀ y, g (b,y) = g' (b,y)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ u in 𝓝 b, ∀ y ∈ S,
      ‖f (g (u,y)) - f (g' (u,y))‖ ≤ L * ‖q (g (u,y)) - q (g' (u,y))‖ := by
  let P (u : ℝ × B) (y : Y) :=
    ‖f (g (u.2,y)) - f (g' (u.2,y))‖ ≤ u.1 * ‖q (g (u.2,y)) - q (g' (u.2,y))‖
  have he : ∀ᶠ z in ((atTop : Filter ℝ) ×ˢ 𝓝 b) ×ˢ 𝓝ˢ S, P z.1 z.2 := by
    apply hS.mem_prod_nhdsSet_of_forall
    intro y _
    obtain ⟨L,_,hl⟩ := h (g (b,y))
    let l := ((atTop : Filter ℝ) ×ˢ 𝓝 b) ×ˢ 𝓝 y
    have ht : Tendsto (fun z : (ℝ × B) × Y => (g (z.1.2,z.2),g' (z.1.2,z.2))) l
        (𝓝 (g (b,y),g (b,y))) := by
      apply Tendsto.prodMk_nhds
      · exact (hg.tendsto (b,y)).comp ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
      · rw [heq]
        exact (hg'.tendsto (b,y)).comp ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    have hL : Tendsto (fun z : (ℝ × B) × Y => z.1.1) l atTop := tendsto_fst.comp tendsto_fst
    filter_upwards [ht.eventually hl,hL.eventually (eventually_ge_atTop L)] with z hz hle
    exact hz.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  have hu : ∀ᶠ u in (atTop : Filter ℝ) ×ˢ 𝓝 b, ∀ y ∈ S, P u y :=
    he.curry.mono fun _ hu => hu.self_of_nhdsSet
  obtain ⟨a,ha,c,hc,hac⟩ := eventually_prod_iff.mp hu
  obtain ⟨L,hL,hn⟩ := (ha.and (eventually_ge_atTop 0)).exists
  exact ⟨L,hn,hc.mono fun _ hc' => hac hL hc'⟩

/-- For a compactly supported function, the same estimate applies uniformly
on the whole space to small translations in the first variable. -/
theorem LocallyLipschitzIn.translation {B Y : Type*} [AddGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [LocallyCompactSpace B] [TopologicalSpace Y]
    {v : B × Y → A} {k : B × Y → ℂ} (h : LocallyLipschitzIn v k) (hc : HasCompactSupport k) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ b in 𝓝 (0 : B), ∀ x y,
      ‖k (x-b,y) - k (x,y)‖ ≤ L * ‖v (x-b,y) - v (x,y)‖ := by
  obtain ⟨U,hU,h0⟩ := exists_compact_mem_nhds (0 : B)
  let j (z : B × (B × Y)) := (z.2.1 + z.1,z.2.2)
  let g (z : B × (B × Y)) := (z.2.1 - z.1,z.2.2)
  let S := tsupport k ∪ j '' (U ×ˢ tsupport k)
  have hS : IsCompact S := hc.isCompact.union ((hU.prod hc.isCompact).image (show Continuous j by
    unfold j
    fun_prop))
  obtain ⟨L,hL,he⟩ := h.uniform hS (b := 0) (show Continuous g by unfold g; fun_prop)
    continuous_snd (fun y => by simp [g])
  refine ⟨L,hL,?_⟩
  filter_upwards [he,h0] with b hb hbu x y
  by_cases hy : (x,y) ∈ S
  · exact hb (x,y) hy
  have hz : k (x-b,y) = 0 := by
    by_contra hne
    exact hy (.inr ⟨(b,x-b,y),⟨hbu,subset_tsupport k hne⟩,by simp [j]⟩)
  have hw : k (x,y) = 0 := by
    by_contra hne
    exact hy (.inl (subset_tsupport k hne))
  rw [hz,hw,sub_zero,norm_zero]
  exact mul_nonneg hL (norm_nonneg _)

namespace ProductAssembly
variable {G H E : Type*} [Group G] [Group H] [Group E]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace E] [ContinuousMul G] [ContinuousMul H]
    {π : ProductAssembly G H E}

/-- The finite tensor can be frozen locally before descent through the product map. -/
theorem Factors.locallyLipschitzIn {k : E → ℂ} {a : G → ℂ} {d : H → ℂ} (h : π.Factors k a d)
    {v : E → A} {w : G → A} (hv : ∀ g y, v (π.hom (g,y)) = w g)
    (ha : LocallyLipschitzIn w a) (hd : IsLocallyConstant d) : LocallyLipschitzIn v k := by
  have ho : IsOpenQuotientMap π.hom := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (π.proper.isClosedMap.isQuotientMap π.proper.continuous π.onto)
  intro z
  obtain ⟨⟨g,y⟩,rfl⟩ := π.onto z
  obtain ⟨L,hL,hl⟩ := ha g
  refine ⟨L * ‖d y‖, mul_nonneg hL (norm_nonneg _), ?_⟩
  have he := (IsLocallyConstant.iff_eventually_eq _).mp hd y
  have hem := (ho.prodMap ho).map_nhds_eq ((g,y),(g,y))
  change Filter.map _ _ = 𝓝 (π.hom (g,y),π.hom (g,y)) at hem
  rw [← hem, eventually_map]
  have ht : Continuous (fun z : (G × H) × (G × H) => (z.1.1,z.2.1)) := by fun_prop
  filter_upwards [(ht.tendsto ((g,y),(g,y))).eventually hl,
    ((continuous_snd.comp continuous_fst).tendsto ((g,y),(g,y))).eventually he,
    ((continuous_snd.comp continuous_snd).tendsto ((g,y),(g,y))).eventually he] with z hz hy hy'
  change d z.1.2 = d y at hy
  change d z.2.2 = d y at hy'
  change ‖k (π.hom (z.1.1,z.1.2)) - k (π.hom (z.2.1,z.2.2))‖ ≤ _
  rw [h,h,hy,hy',← sub_mul,norm_mul]
  change _ ≤ L * ‖d y‖ * ‖v (π.hom (z.1.1,z.1.2)) - v (π.hom (z.2.1,z.2.2))‖
  rw [hv,hv,mul_right_comm L]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

end ProductAssembly

/-- A local smooth function of a unit in a Banach algebra admits a bound
in the norm of the underlying algebra. -/
theorem locallyLipschitzIn_units {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    {p : X → Rˣ} (hp : Continuous p)
    (h : ∀ x, ∃ F : Rˣ → ℂ, ContMDiffAt 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ F (p x) ∧
      ∀ᶠ y in 𝓝 x, f y = F (p y)) :
    LocallyLipschitzIn (fun x => (p x).val) f := by
  intro x
  obtain ⟨F,hF,he⟩ := h x
  let e := extChartAt 𝓘(ℝ, R) (p x)
  have hc : ContMDiffAt 𝓘(ℝ, R) 𝓘(ℝ, R) ∞ e.symm (e (p x)) := by
    have ht := contMDiffWithinAt_extChartAt_symm_range (I := 𝓘(ℝ, R)) (n := ∞) (p x)
      (mem_extChartAt_target (p x))
    rwa [modelWithCornersSelf_coe, Set.range_id, contMDiffWithinAt_univ] at ht
  have hi (u : Rˣ) : e.symm (e u) = u := e.left_inv (by
    rw [extChartAt_source, Units.chartAt_source]
    exact Set.mem_univ _)
  have hs : ContDiffAt ℝ ∞ (F ∘ e.symm) (e (p x)) := by
    have hf : ContMDiffAt 𝓘(ℝ, R) 𝓘(ℝ, ℂ) ∞ F (e.symm (e (p x))) := by rwa [hi]
    exact contMDiffAt_iff_contDiffAt.mp (hf.comp _ hc)
  obtain ⟨L,S,hS,hL⟩ := (hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  refine ⟨L,L.coe_nonneg,?_⟩
  have ht : Continuous (e ∘ p) := Units.continuous_val.comp hp
  have hu : ∀ᶠ y in 𝓝 x, e (p y) ∈ S ∧ f y = F (p y) :=
    ((ht.tendsto x).eventually (show ∀ᶠ z in 𝓝 (e (p x)), z ∈ S from hS)).and he
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually hu,
    (continuous_snd.tendsto (x,x)).eventually hu] with z hz hz'
  have hm := hL.dist_le_mul _ hz.1 _ hz'.1
  simp only [Function.comp_apply,hi,dist_eq_norm] at hm
  rw [hz.2,hz'.2]
  exact hm

open _root_.MeasureTheory

/-- Integrating over the split factor preserves the bound in the coordinates
of the norm-one section. -/
theorem LocallyLipschitzIn.normalizedSplit
    {E T M R : Type*} [Group E] [TopologicalSpace E] [Group T] [TopologicalSpace T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T] [Group M] [TopologicalSpace M]
    [NormedRing R] (e : E ≃ₜ* T × M) (α : Measure T) [IsLocallyFiniteMeasure α]
    {v : E →* R} (hv : Continuous v) {k : E → ℂ}
    (hk : Continuous k) (hK : HasCompactSupport k) (h : LocallyLipschitzIn v k) (c : ℂ) :
    LocallyLipschitzIn (fun x => v (e.symm (1,x))) (kpTraceNormalizedSplit e α c k) := by
  let S := (fun y => (e y).1) '' tsupport k
  have hS : IsCompact S := hK.isCompact.image (continuous_fst.comp e.continuous)
  let F (x : M) (t : T) := c⁻¹ * k (e.symm (t,x))
  have hf (x : M) : Continuous (F x) :=
    continuous_const.mul (hk.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have hi (x : M) : IntegrableOn (F x) S α := (hf x).continuousOn.integrableOn_compact hS
  have he (x : M) : kpTraceNormalizedSplit e α c k x = ∫ t in S, F x t ∂α := by
    change (∫ t, F x t ∂α) = _
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro t ht
    apply mul_eq_zero_of_right
    by_contra hn
    exact ht ⟨_,subset_tsupport k hn,by simp⟩
  have hm : Continuous (fun t : T => v (e.symm (t,1))) :=
    hv.comp (e.symm.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hm.continuousOn
  intro x
  let g (p : (M × M) × T) := e.symm (p.2,p.1.1)
  let g' (p : (M × M) × T) := e.symm (p.2,p.1.2)
  have hg : Continuous g := e.symm.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have hg' : Continuous g' := e.symm.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  obtain ⟨L,hL,hl⟩ := (h.const_mul c⁻¹).uniform hS (b := (x,x)) hg hg' (fun _ => rfl)
  refine ⟨L * |B| * α.real S, by positivity, ?_⟩
  filter_upwards [hl] with z hz
  rw [he,he,← integral_sub (hi _) (hi _),mul_right_comm (L * |B|),mul_assoc L |B|]
  apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
  intro t ht
  refine (hz t ht).trans (mul_le_mul_of_nonneg_left ?_ hL)
  have hv' (u : M) : v (e.symm (t,u)) = v (e.symm (t,1)) * v (e.symm (1,u)) := by
    rw [← map_mul,← map_mul]
    simp
  dsimp only [g,g']
  rw [hv' z.1,hv' z.2,← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hB t ht).trans (le_abs_self _))
    (norm_nonneg _))

end Langlands.KazhdanPatterson.KPArchRadial
