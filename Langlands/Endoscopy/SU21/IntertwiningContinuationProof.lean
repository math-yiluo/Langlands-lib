import Langlands.Endoscopy.SU21.IntertwiningContinuation
import Langlands.Endoscopy.SU21.JacquetProof
import Langlands.Endoscopy.SU21.TestSectionProof
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # A common denominator for the intertwining operator on SU(2,1) -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root Filter Topology

namespace Langlands.Endoscopy.SU21

open private row_identity upper_decomp last_row cell_row skewPart_pivot continuous_entry
  continuous_skewPart from Langlands.Endoscopy.SU21.TestSectionProof

open private line_topology' from Langlands.Endoscopy.SU21.JacquetProof

universe u v

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.secondCountableTopology

namespace Continuation

private theorem entire_ext {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ s : ℂ, 0 < s.re → f s = g s) : f = g := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
    (z₀ := 1)
  filter_upwards [Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 0 < (1 : ℂ).re by simp))] with s hs
  exact he s hs

/-- A locally constant family with common compact support has an entire integral
when each of its evaluations is entire. -/
theorem entire_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    {H : X → ℂ → ℂ} (hl : IsLocallyConstant H) (hd : ∀ x, Differentiable ℂ (H x))
    {K : Set X} (hK : IsCompact K) (hs : ∀ x ∉ K, H x = 0) :
    Differentiable ℂ (fun s => ∫ x, H x s ∂ν) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hr := (hl.comp_continuous (continuous_subtype_val (p := fun x => x ∈ K))).range_finite
  let S := hr.toFinset
  let A := fun q => K ∩ {x | H x = q}
  have hA (q) : MeasurableSet (A q) := hK.measurableSet.inter (hl.isClosed_fiber q).measurableSet
  have hfin (q) : ν (A q) ≠ ⊤ := (hK.inter_right (hl.isClosed_fiber q)).measure_lt_top.ne
  have heq : (fun s => ∫ x, H x s ∂ν) =
      (fun s => ∑ q ∈ S, ν.real (A q) • q s) := by
    funext s
    have hp (x : X) : H x s = ∑ q ∈ S, (A q).indicator (fun _ => q s) x := by
      by_cases hx : x ∈ K
      · have hm : H x ∈ S := hr.mem_toFinset.mpr ⟨⟨x, hx⟩, rfl⟩
        rw [Finset.sum_eq_single_of_mem (H x) hm]
        · exact (Set.indicator_of_mem (show x ∈ A (H x) from ⟨hx, rfl⟩) (fun _ => H x s)).symm
        · intro q _ hq
          exact Set.indicator_of_notMem (fun h => hq h.2.symm) _
      · rw [hs x hx, Pi.zero_apply]
        exact (Finset.sum_eq_zero fun q _ => Set.indicator_of_notMem (fun h => hx h.1) _).symm
    simp_rw [hp]
    have hi (q) : Integrable ((A q).indicator (fun _ => q s)) ν :=
      (integrable_indicator_iff (hA q)).mpr (integrableOn_const (hfin q))
    rw [integral_finsetSum S (fun q _ => hi q)]
    exact Finset.sum_congr rfl fun q _ => integral_indicator_const (q s) (hA q)
  rw [heq]
  refine Differentiable.fun_sum fun q hq => ?_
  obtain ⟨x, rfl⟩ := hr.mem_toFinset.mp hq
  exact (hd x.val).const_smul (ν.real (A (H x.val)))

variable {F : Type u} {E : Type v} [Field F] [Field E] [CharZero E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "Mat" => Matrix (Fin 3) (Fin 3) E
local notation "σ" => conjugation F E
local notation "𝐍" => LocalField.residueNormalizedAbsoluteValue

private def coords (g : group F E) : E × TraceZero F E :=
  ((g.val : Mat) 2 1 / (g.val : Mat) 2 0,
    skewPart F ((g.val : Mat) 2 2 / (g.val : Mat) 2 0))

private theorem coords_cell (x : E) (y : TraceZero F E) :
    coords ((w F E)⁻¹ * n x y) = (x, y) := by
  obtain ⟨h0, h1, h2⟩ := cell_row x y
  rw [coords, h0, h1, h2, div_one, div_one, skewPart_pivot]

private theorem coords_left (a : Eˣ) (b : E) (c : TraceZero F E) (g : group F E) :
    coords (m F E a * n b c * g) = coords g := by
  have h : (σ a.val)⁻¹ ≠ 0 := inv_ne_zero (by simp)
  simp only [coords, last_row, mul_div_mul_left _ _ h]

variable [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
variable {χ : Quasicharacter E} {μ : ContinuousMonoidHom (normOne F E) ℂˣ}
  {f : ℂ → group F E → ℂ}

/-- The closed cell is disjoint from the support of a family vanishing at `1`. -/
private theorem entry_ne_zero (hf : IsEntireSection χ μ f) (h1 : ∀ s, f s 1 = 0)
    (g : group F E) (hg : Function.swap f g ≠ 0) : (g.val : Mat) 2 0 ≠ 0 := by
  intro h20
  have hrow := row_identity g
  simp only [h20, map_zero, zero_mul, mul_zero, add_zero] at hrow
  have h21 : (g.val : Mat) 2 1 = 0 := by
    rcases mul_eq_zero.mp hrow.symm with h | h
    · exact h
    · simpa using h
  obtain ⟨a, b, c, rfl⟩ := upper_decomp g h20 h21
  apply hg
  funext s
  change f s (m F E a * n b c) = 0
  rw [← mul_one (m F E a * n b c), (hf.1 s).2, h1, mul_zero]

section Weights

omit [CharZero E]

private def weight (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (a : Eˣ) (s : ℂ) : ℂ :=
  (χ a : ℂ) * (μ ((ratio F a)⁻¹) : ℂ) * TateRecovery.absPower a (s + 1)

private theorem entire_weight (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (a : Eˣ) : Differentiable ℂ (weight χ μ a) := by
  unfold weight TateRecovery.absPower
  fun_prop

private theorem weight_norm (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    (a : Eˣ) (s : ℂ) : ‖weight χ μ a s‖ = 𝐍 E a ^ (s.re + 1) := by
  rw [weight, norm_mul, norm_mul, hχ, hμ, norm_absPower, one_mul, one_mul,
    Complex.add_re, Complex.one_re]

end Weights

private def difference (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (f : ℂ → group F E → ℂ) (a : Eˣ) (g : group F E) (s : ℂ) (x : group F E) : ℂ :=
  f s (x * (m F E a * g)) - weight χ μ a s * f s (x * g)

private theorem difference_one (hf : IsEntireSection χ μ f) (a : Eˣ) (g : group F E) (s : ℂ) :
    difference χ μ f a g s 1 = 0 := by
  have h := (hf.1 s).2 a 0 0 g
  rw [n_zero, mul_one] at h
  rw [difference, one_mul, one_mul, h, weight, sub_self]

private theorem entire_difference (hf : IsEntireSection χ μ f) (a : Eˣ) (g : group F E) :
    IsEntireSection χ μ (difference χ μ f a g) := by
  have hl : IsLocallyConstant (Function.swap (difference χ μ f a g)) := by
    have h (t : group F E) : IsLocallyConstant (fun x => Function.swap f (x * t)) :=
      hf.2.1.comp_continuous (continuous_id.mul continuous_const)
    exact (h (m F E a * g)).sub ((IsLocallyConstant.const (weight χ μ a)).mul (h g))
  refine ⟨fun s => ⟨hl.comp (fun q => q s), ?_⟩, hl, fun x => ?_⟩
  · intro b u v x
    simp only [difference, mul_assoc (m F E b * n u v), (hf.1 s).2]
    ring
  · exact (hf.2.2 _).sub ((entire_weight χ μ a).mul (hf.2.2 _))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [IsModuleTopology F E]

/-- A common compact set for the open-cell restrictions of the entire family. -/
theorem compact_cell (hf : IsEntireSection χ μ f) (h1 : ∀ s, f s 1 = 0) :
    ∃ K : Set (E × TraceZero F E), IsCompact K ∧
      ∀ p ∉ K, Function.swap f ((w F E)⁻¹ * n p.1 p.2) = 0 := by
  obtain ⟨C, hC, hc⟩ := cover (1 : group F E)
  simp only [mul_one] at hc
  let D := C ∩ {g | Function.swap f g = 0}ᶜ
  have hD : IsCompact D := hC.inter_right (hf.2.1.isOpen_fiber 0).isClosed_compl
  have h0 : ∀ g ∈ D, (g.val : Mat) 2 0 ≠ 0 := fun g hg => entry_ne_zero hf h1 g hg.2
  have hdiv (j : Fin 3) : ContinuousOn (fun g => (g.val : Mat) 2 j / (g.val : Mat) 2 0) D :=
    (continuous_entry 2 j).continuousOn.div (continuous_entry 2 0).continuousOn h0
  have hd : ContinuousOn coords D :=
    (hdiv 1).prodMk (continuous_skewPart.comp_continuousOn (hdiv 2))
  refine ⟨coords '' D, hD.image_of_continuousOn hd, ?_⟩
  rintro ⟨x, y⟩ hout
  by_contra hn
  apply hout
  rcases hc x y with ⟨hmem, -⟩ | ⟨a, b, c, g, hg, he, -, -⟩
  · exact ⟨_, ⟨hmem, hn⟩, coords_cell x y⟩
  · refine ⟨g, ⟨hg, ?_⟩, by rw [← coords_left a b c, ← he, coords_cell]⟩
    intro hz
    apply hn
    funext s
    change f s ((w F E)⁻¹ * n x y) = 0
    rw [he, (hf.1 s).2, show f s g = 0 from congrFun hz s, mul_zero]

/-- Simultaneous right invariance on a translate of the open cell. -/
private theorem stable (hf : IsEntireSection χ μ f) (g : group F E) :
    ∀ᶠ k in 𝓝 (1 : group F E), ∀ s x y, cell (f s) (g * k) x y = cell (f s) g x y := by
  obtain ⟨C, hC, hcov⟩ := cover g
  filter_upwards [eventually_mul_right_eq hf.2.1 hC] with k hk s x y
  have he (h) (hh : h ∈ C) : f s (h * k) = f s h := congrFun (hk h hh) s
  simp only [cell]
  rcases hcov x y with ⟨hmem, -⟩ | ⟨t, b, c, h, hh, heq, -, -⟩
  · rw [← mul_assoc, he _ hmem]
  · rw [← mul_assoc, heq, mul_assoc _ h k, (hf.1 s).2, (hf.1 s).2, he h hh]

private def denominator (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (a : Eˣ) (s : ℂ) : ℂ := weight (reflected F χ) μ a (-s) - weight χ μ a s

omit [CharZero E] [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem denominator_ne (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    {a : Eˣ} (ha : 𝐍 E a < 1) {s : ℂ} (hs : 0 < s.re) : denominator χ μ a s ≠ 0 := by
  have hr (b : Eˣ) : ‖(reflected F χ b : ℂ)‖ = 1 := by
    change ‖(↑((χ (barHom F b))⁻¹) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  have hlt : ‖weight χ μ a s‖ < ‖weight (reflected F χ) μ a (-s)‖ := by
    rw [weight_norm hχ hμ, weight_norm hr hμ, Complex.neg_re]
    exact Real.rpow_lt_rpow_of_exponent_gt ((AbsoluteValue.pos_iff _).mpr a.ne_zero) ha
      (by linarith)
  exact sub_ne_zero.mpr (fun h => hlt.ne' (congrArg norm h))

variable [MeasurableSpace E] [BorelSpace E]
  (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))

private def numerator (χ : Quasicharacter E) (μ : ContinuousMonoidHom (normOne F E) ℂˣ)
    (f : ℂ → group F E → ℂ) (a : Eˣ) (s : ℂ) (g : group F E) : ℂ :=
  ∫ p : E × TraceZero F E, difference χ μ f a g s ((w F E)⁻¹ * n p.1 p.2)
    ∂dx.measure.prod dy.measure

private theorem entire_numerator (hf : IsEntireSection χ μ f) (a : Eˣ) (g : group F E) :
    Differentiable ℂ (fun s => numerator dx dy χ μ f a s g) := by
  have hd := entire_difference hf a g
  obtain ⟨K, hK, hzero⟩ := compact_cell hd (difference_one hf a g)
  have hc : Continuous (fun p : E × TraceZero F E => (w F E)⁻¹ * n p.1 p.2) :=
    continuous_const.mul continuous_n
  exact entire_integral (dx.measure.prod dy.measure) (hd.2.1.comp_continuous hc)
    (fun _ => hd.2.2 _) hK hzero

omit [BorelSpace E] in
private theorem smooth_numerator (hf : IsEntireSection χ μ f) (a : Eˣ) :
    IsLocallyConstant (Function.swap (numerator dx dy χ μ f a)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  rw [← map_mul_left_nhds_one g, Filter.eventually_map]
  filter_upwards [stable hf g, stable hf (m F E a * g)] with k hk hk'
  funext s
  apply integral_congr_ae
  filter_upwards with p
  change cell (f s) (m F E a * (g * k)) p.1 p.2 - weight χ μ a s * cell (f s) (g * k) p.1 p.2 =
    cell (f s) (m F E a * g) p.1 p.2 - weight χ μ a s * cell (f s) g p.1 p.2
  rw [← mul_assoc, hk', hk]

variable [CharZero F] [MeasurableSpace F] [BorelSpace F]

/-- On the half-plane of convergence, the torus difference acts on the integral
by the difference of reflected and initial inducing weights. -/
private theorem comparison (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    (hf : IsEntireSection χ μ f) (a : Eˣ) {s : ℂ} (hs : 0 < s.re) (g : group F E) :
    numerator dx dy χ μ f a s g = denominator χ μ a s * intertwine dx dy (f s) g := by
  obtain ⟨_, _⟩ := line_topology' (F := F) (E := E)
  have hi := ((jacquet F E dx dy χ μ hχ hμ s).2 hs).1 _ (hf.1 s)
  have he (t : group F E) : (∫ p, Function.uncurry (cell (f s) t) p ∂dx.measure.prod dy.measure) =
      intertwine dx dy (f s) t := integral_prod _ (hi t)
  have hw := intertwine_law dx dy (hf.1 s) a 0 0 g
  rw [n_zero, mul_one] at hw
  change (∫ p, Function.uncurry (cell (f s) (m F E a * g)) p -
    weight χ μ a s * Function.uncurry (cell (f s) g) p ∂dx.measure.prod dy.measure) = _
  rw [integral_sub (hi _) ((hi g).const_mul _), integral_const_mul, he, he, hw,
    denominator, sub_mul]
  rfl

private theorem numerator_law (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    (hf : IsEntireSection χ μ f) (a b : Eˣ) (x : E) (y : TraceZero F E) (g : group F E) :
    (fun s => numerator dx dy χ μ f a s (m F E b * n x y * g)) =
      (fun s => weight (reflected F χ) μ b (-s) * numerator dx dy χ μ f a s g) := by
  refine entire_ext (entire_numerator dx dy hf a _)
    (((entire_weight (reflected F χ) μ b).comp differentiable_id.neg).mul
      (entire_numerator dx dy hf a g)) ?_
  intro s hs
  rw [comparison dx dy hχ hμ hf a hs, comparison dx dy hχ hμ hf a hs,
    intertwine_law dx dy (hf.1 s), weight, mul_left_comm]

private theorem continued (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1)
    (hf : IsEntireSection χ μ f) {a : Eˣ} (ha : 𝐍 E a < 1) :
    IsContinuedImage dx dy χ μ f (denominator χ μ a) (numerator dx dy χ μ f a) := by
  have hl := smooth_numerator dx dy hf a
  refine ⟨((entire_weight (reflected F χ) μ a).comp differentiable_id.neg).sub
    (entire_weight χ μ a), ⟨?_, ?_, ?_⟩, fun s hs =>
    ⟨denominator_ne hχ hμ ha hs, comparison dx dy hχ hμ hf a hs⟩⟩
  · intro t
    refine ⟨hl.comp (fun q => q (-t)), fun b x y g => ?_⟩
    have h := congrFun (numerator_law dx dy hχ hμ hf a b x y g) (-t)
    simp only [neg_neg] at h
    exact h
  · exact hl.comp (fun q t => q (-t))
  · intro g
    exact (entire_numerator dx dy hf a g).comp differentiable_id.neg

omit [CharZero F] [MeasurableSpace F] [BorelSpace F] [BorelSpace E]
  [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] in
private theorem unique {d : ℂ → ℂ} {j k : ℂ → group F E → ℂ}
    (hj : IsContinuedImage dx dy χ μ f d j) (hk : IsContinuedImage dx dy χ μ f d k) : j = k := by
  funext s g
  have hd (l : ℂ → group F E → ℂ) (hl : IsContinuedImage dx dy χ μ f d l) :
      Differentiable ℂ (fun z => l z g) := by
    have h : Differentiable ℂ (fun z => l (-(-z)) g) :=
      (hl.2.1.2.2 g).comp differentiable_id.neg
    simpa only [neg_neg] using h
  exact congrFun (entire_ext (hd j hj) (hd k hk) (fun z hz =>
    ((hj.2.2 z hz).2 g).trans ((hk.2.2 z hz).2 g).symm)) s

end Continuation

open Continuation in
/-- Meromorphic continuation with a common denominator, as in AGIKMS §2.7, p. 60. -/
theorem intertwiningContinuation (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] :
    IntertwiningContinuationStatement F E := by
  intro dx dy χ μ hχ hμ
  let a := Units.mk0 (LocalField.uniformizer E) (LocalField.uniformizer_ne_zero E)
  have ha : LocalField.residueNormalizedAbsoluteValue E (a : E) < 1 := by
    change LocalField.residueNormalizedAbsoluteValue E (LocalField.uniformizer E) < 1
    rw [LocalField.residueNormalizedAbsoluteValue_of_ord_one E (LocalField.ord_uniformizer E)]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast LocalField.residueCardinality_gt_one E
  refine ⟨denominator χ μ a, fun f hf => ?_⟩
  have hj := continued dx dy hχ hμ hf ha
  exact ⟨numerator dx dy χ μ f a, hj, fun k hk => Continuation.unique dx dy hk hj⟩

end Langlands.Endoscopy.SU21
