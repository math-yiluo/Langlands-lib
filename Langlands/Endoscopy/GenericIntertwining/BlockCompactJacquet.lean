import Langlands.Endoscopy.GenericIntertwining.BlockChamber

/-! # Compactly supported scalar restrictions to the long cell -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Whittaker MeasureTheory BlockLine
open scoped _root_.Topology

universe u v

/-- A compactly supported integrand multiplied by a locally constant family of
entire weights. Integrability at one point suffices when the weights are units. -/
theorem compactTwistIntegral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) {f : X → ℂ} (hc : HasCompactSupport f)
    {w : X → ℂ → ℂˣ} (hl : IsLocallyConstant w)
    (ha : ∀ x, AnalyticOnNhd ℂ (fun z => (w x z : ℂ)) Set.univ)
    {a : ℂ} (hi : Integrable (fun x => (w x a : ℂ) * f x) μ) :
    (∀ z, Integrable (fun x => (w x z : ℂ) * f x) μ) ∧
      AnalyticOnNhd ℂ (fun z => ∫ x, (w x z : ℂ) * f x ∂μ) Set.univ := by
  classical
  let : CompactSpace (tsupport f) := isCompact_iff_compactSpace.mp hc
  have hfin := (hl.comp_continuous (continuous_subtype_val (p := fun x => x ∈ tsupport f))).range_finite
  let s := hfin.toFinset
  let b (r : ℂ → ℂˣ) := {x | w x = r}.indicator (fun x => (w x a : ℂ) * f x)
  have hb (r : ℂ → ℂˣ) : Integrable (b r) μ := hi.indicator (hl.isOpen_fiber r).measurableSet
  let c (r : ℂ → ℂˣ) (z : ℂ) := (r z : ℂ) * (r a : ℂ)⁻¹
  have he (z : ℂ) : (fun x => (w x z : ℂ) * f x) =
      fun x => ∑ r ∈ s, c r z * b r x := by
    funext x
    by_cases hx : f x = 0
    · simp [b, Set.indicator, hx]
    have hm : w x ∈ s := hfin.mem_toFinset.mpr ⟨⟨x, subset_tsupport f hx⟩, rfl⟩
    rw [Finset.sum_eq_single_of_mem (w x) hm]
    · simp [b, c, mul_assoc]
    · intro r _ hr
      simp [b, Ne.symm hr]
  have ht (z : ℂ) (r : ℂ → ℂˣ) (_ : r ∈ s) : Integrable (fun x => c r z * b r x) μ :=
    (hb r).const_mul _
  refine ⟨fun z => by rw [he z]; exact integrable_finsetSum s (ht z), ?_⟩
  have hsum (z : ℂ) : (∫ x, (w x z : ℂ) * f x ∂μ) =
      ∑ r ∈ s, c r z * ∫ x, b r x ∂μ := by
    rw [he z, integral_finsetSum s (ht z)]
    simp only [integral_const_mul]
  rw [funext hsum]
  refine Finset.analyticOnNhd_fun_sum s fun r hr => ?_
  obtain ⟨x, rfl⟩ := hfin.mem_toFinset.mp hr
  exact ((ha x.val).mul analyticOnNhd_const).mul analyticOnNhd_const

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable {N : ℕ} {B : BlockShape N}
local notation "T₀" => F.canonicalTopologicalData

/-- The Iwasawa weights on a whole line are constant on each right coset
of the maximal compact. -/
theorem iwasawaTwist_locallyConstant (r : ℂ → Fin B.length → ℂ) :
    IsLocallyConstant (fun g : GeneralLinear N F.Carrier => fun z => iwasawaTwist T₀ B (r z) g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  have hc : ContinuousAt (fun x => g⁻¹ * x) g := by fun_prop
  have hm : g⁻¹ * g ∈ maximalCompactOpen T₀ (N := N) := by
    rw [inv_mul_cancel]
    exact one_mem _
  filter_upwards [hc.preimage_mem_nhds ((maximalCompactOpen T₀).isOpen.mem_nhds hm)] with x hx
  funext z
  exact (congrArg (iwasawaTwist T₀ B (r z)) (mul_inv_cancel_left g x).symm).trans
    (iwasawaTwist_mul_maximalCompact _ _ ((mem_maximalCompactOpen T₀ _).mp hx))

theorem iwasawaTwist_analytic (r : ℂ → Fin B.length → ℂ)
    (hr : ∀ i, AnalyticOnNhd ℂ (fun z => r z i) Set.univ) (g : GeneralLinear N F.Carrier) :
    AnalyticOnNhd ℂ (fun z => (iwasawaTwist T₀ B (r z) g : ℂ)) Set.univ := by
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T₀ B g
  let m := B.leviProjection F.Carrier ⟨q, hq⟩
  have h (z : ℂ) : (iwasawaTwist T₀ B (r z) (q * k) : ℂ) =
      ∏ i, (F.canonicalTopologicalData.determinantComplexPower (B.size i) (r z i) (m i) : ℂ) := by
    rw [iwasawaTwist_mul _ (⟨q, hq⟩ : B.parabolic F.Carrier) hk]
    exact Units.coe_prod _ _
  rw [funext h]
  refine Finset.analyticOnNhd_fun_prod _ fun i _ => ?_
  have hn := (F.canonicalTopologicalData.determinantComplexPower (B.size i) 1 (m i)).ne_zero
  rw [F.canonicalTopologicalData.determinantComplexPower_apply, Complex.cpow_one] at hn
  simp only [F.canonicalTopologicalData.determinantComplexPower_apply, Complex.cpow_def_of_ne_zero hn]
  exact (analyticOnNhd_const.mul (hr i)).cexp

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  {μ : Measure F.Carrier} [μ.IsAddHaarMeasure]
  {π : Blocks.{u,v} F.canonicalTopologicalData B} {ψ : UnitaryAdditiveCharacter F.Carrier}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
    ((standard F B).ind (leviAction F B π s))}

local notation "C" => jacquetCell F B μ

/-- The scalar function on the reversed radical, with the inverse generic
character, for a section in the normalized intertwining model. -/
def cellRestriction (ψ : UnitaryAdditiveCharacter F.Carrier)
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    {s : Fin B.length → ℂ} (f : induced T₀ B π s) : (jacquetCell F B μ).domain → ℂ :=
  (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N) (standard F B) (leviAction F B π s) ω (source F B π s f)

theorem cellRestriction_extend {s : Fin B.length → ℂ} (f : induced T₀ B π s)
    (t : Fin B.length → ℂ) (n : (C).domain) :
    cellRestriction ψ μ ω (extendParameter f t) n =
      (iwasawaTwist T₀ B (fun i => t i - s i) ((C).long⁻¹ * n.val) : ℂ) *
        cellRestriction ψ μ ω f n := by
  simp only [cellRestriction, JacquetCell.integrand, source_eval, inducedEval_extendParameter,
    map_smul, smul_eq_mul, mul_assoc]

/-- Even at parameters outside the initial chamber, the Jacquet value on
any section with compactly supported scalar restriction is the ordinary integral. -/
theorem JacquetFamily.integral_of_compactSupport (h : JacquetFamily F B π ψ μ ω Ω)
    {s : Fin B.length → ℂ} (f : induced T₀ B π s)
    (hc : HasCompactSupport (cellRestriction ψ μ ω f)) :
    Integrable (cellRestriction ψ μ ω f) (C).μ ∧
      (∫ n, cellRestriction ψ μ ω f n ∂(C).μ) = (Ω s).val (source F B π s f) := by
  let d := descending B.length
  let r (z : ℂ) := s + parameter d z
  obtain ⟨A, hA, _⟩ := h.continues s d (descending_anti B.length)
  let g (z : ℂ) := source F B π (r z) (extendParameter f (r z))
  have hflat : Flat (standard F B) (maximalCompact T₀ N) (fun z => leviAction F B π (r z)) g := by
    intro z k hk
    change (standard F B).eval _ (source F B π _ _) k = (standard F B).eval _ (source F B π _ _) k
    rw [source_eval, source_eval]
    exact congrFun ((compactRestriction_extendParameter f (r z)).trans
      (compactRestriction_extendParameter f (r 0)).symm) ⟨k, hk⟩
  let u (z : ℂ) (i : Fin B.length) := r z i - s i
  let w (n : (C).domain) (z : ℂ) := iwasawaTwist T₀ B (u z) ((C).long⁻¹ * n.val)
  have hl : IsLocallyConstant w :=
    (iwasawaTwist_locallyConstant (F := F) (B := B) u).comp_continuous
      (show Continuous (fun n : (C).domain => (C).long⁻¹ * n.val) by fun_prop)
  have hu (i : Fin B.length) : AnalyticOnNhd ℂ (fun z => u z i) Set.univ := by
    change AnalyticOnNhd ℂ (fun z : ℂ => s i + d i * z - s i) Set.univ
    exact (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub analyticOnNhd_const
  have hw (n : (C).domain) : AnalyticOnNhd ℂ (fun z => (w n z : ℂ)) Set.univ :=
    iwasawaTwist_analytic (F := F) (B := B) u hu _
  have he (z : ℂ) : cellRestriction ψ μ ω (extendParameter f (r z)) =
      (fun n => (w n z : ℂ) * cellRestriction ψ μ ω f n) :=
    funext (cellRestriction_extend f (r z))
  obtain ⟨a, ha⟩ := hA.nonempty
  have hi : Integrable (cellRestriction ψ μ ω (extendParameter f (r a))) (C).μ :=
    (hA.integral a ha (g a)).1
  rw [he a] at hi
  obtain ⟨hint, han⟩ := compactTwistIntegral (C).μ hc hl hw hi
  have hval := hA.eval_zero hflat han (fun z _ => by
    change Integrable (cellRestriction ψ μ ω (extendParameter f (r z))) (C).μ ∧
      (∫ n, cellRestriction ψ μ ω (extendParameter f (r z)) n ∂(C).μ) = _
    rw [he z]
    exact ⟨hint z, rfl⟩)
  have hzero : Integrable (cellRestriction ψ μ ω (extendParameter f (r 0))) (C).μ ∧
      (∫ n, cellRestriction ψ μ ω (extendParameter f (r 0)) n ∂(C).μ) =
        (Ω (r 0)).val (source F B π (r 0) (extendParameter f (r 0))) := by
    rw [he 0]
    exact ⟨hint 0, hval.symm⟩
  have hr : r 0 = s := by ext i; simp [r, parameter]
  have hf : extendParameter f s = f := compactRestriction_injective s (compactRestriction_extendParameter f s)
  rwa [hr, hf] at hzero

end Langlands.Endoscopy.GenericIntertwining.BlockModels
