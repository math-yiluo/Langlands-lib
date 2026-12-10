import Langlands.Representation.RealReductive.TwistedWeylParameters
import Langlands.Representation.RealReductive.TwistedOrbitProperProof
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Measures and compactly supported functions in the two components -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 60000
set_option synthInstance.maxHeartbeats 15000

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Set Filter _root_.Topology
open scoped Matrix.Norms.L2Operator Topology

/-- The measure on a second component obtained by a measure-preserving translation
is the image of the measure pulled back from the first component. -/
theorem map_comap_eq_restrict_of_translate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) {e o : X → Y} (he : MeasurableEmbedding e) (r : Y ≃ᵐ Y)
    (hr : MeasurePreserving r μ μ) (ho : o = r ∘ e) :
    (μ.comap e).map o = μ.restrict (Set.range o) := by
  have hp : r ⁻¹' Set.range o = Set.range e := by
    subst o
    ext x
    change (∃ z, r (e z) = r x) ↔ ∃ z, e z = x
    simp only [r.injective.eq_iff]
  calc
    _ = ((μ.comap e).map e).map r := by rw [ho, Measure.map_map r.measurable he.measurable]
    _ = (μ.restrict (Set.range e)).map r := by rw [he.map_comap]
    _ = (μ.map r).restrict (Set.range o) := by rw [r.measurableEmbedding.restrict_map, hp]
    _ = _ := by rw [hr.map_eq]

theorem measure_eq_even_add_odd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) {e o : X → Y} (he : MeasurableEmbedding e) (r : Y ≃ᵐ Y)
    (hr : MeasurePreserving r μ μ) (ho : o = r ∘ e)
    (hc : Set.range o = (Set.range e)ᶜ) :
    μ = (μ.comap e).map e + (μ.comap e).map o := by
  rw [map_comap_eq_restrict_of_translate μ he r hr ho, he.map_comap, hc,
    Measure.restrict_add_restrict_compl he.measurableSet_range]

variable {n : ℕ} {P : Subgroup (ComplexGroup n)}
  {hP : ∀ (g : ComplexGroup n), g ∈ P → (compactInvolution n).inverseUnits g ∈ P}
variable {a : ComplexGroup n} (hTP : squareTorus a ≤ P)

local notation "E" => liftToExtension P hP
local notation "H" => torusInExtension P hP a
local notation "T" => squareTorus a
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "κ" => compactInvolution n
local notation "Reg" => ClozelRealPlace.IsRegular
local notation "ee" => evenIn P hP
local notation "oo" => oddIn P hP
local notation "et" => evenT P hP hTP
local notation "ot" => oddT P hP hTP

private theorem range_oddIn_eq_compl : Set.range oo = (Set.range ee)ᶜ := by
  ext z
  constructor
  · intro hz he
    exact Set.disjoint_left.mp (ranges_evenIn_oddIn_disjoint P hP) he hz
  · intro hz
    exact (even_or_odd P hP z).resolve_left hz

/-- Extend a function on the original group to the odd component by right translation and
assign zero on the even component. -/
def extendOdd (f : P → ℂ) : E → ℂ :=
  (Set.range oo).indicator (f ∘ Function.invFun oo)

@[simp] theorem extendOdd_evenIn (f : P → ℂ) (x : P) : extendOdd (hP := hP) f (ee x) = 0 := by
  rw [extendOdd, indicator_of_notMem]
  exact fun h => Set.disjoint_left.mp (ranges_evenIn_oddIn_disjoint P hP) ⟨x, rfl⟩ h

@[simp] theorem extendOdd_oddIn (f : P → ℂ) (x : P) : extendOdd (hP := hP) f (oo x) = f x := by
  rw [extendOdd, indicator_of_mem (Set.mem_range_self x)]
  exact congrArg f (Function.leftInverse_invFun (oddIn_injective P hP) x)

theorem continuous_extendOdd {f : P → ℂ} (hf : Continuous f) : Continuous (extendOdd (hP := hP) f) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases even_or_odd P hP x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · apply (isOpenEmbedding_evenIn P hP).continuousAt_iff.mp
    simpa only [Function.comp_def, extendOdd_evenIn] using
      (continuousAt_const : ContinuousAt (fun _ : P => (0 : ℂ)) y)
  · apply (isOpenEmbedding_oddIn P hP).continuousAt_iff.mp
    simpa only [Function.comp_def, extendOdd_oddIn] using hf.continuousAt (x := y)

theorem hasCompactSupport_extendOdd {f : P → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (extendOdd (hP := hP) f) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.image (isOpenEmbedding_oddIn P hP).continuous)
  intro x hx
  rcases even_or_odd P hP x with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact False.elim (hx (extendOdd_evenIn f g))
  · exact ⟨g, subset_tsupport f (fun he => hx ((extendOdd_oddIn f g).trans he)), rfl⟩

section AmbientMeasure

variable [MeasurableSpace ↥P] [BorelSpace ↥P]
variable [MeasurableSpace ↥(liftToExtension P hP)] [BorelSpace ↥(liftToExtension P hP)]

theorem map_comap_evenIn_oddIn (μ : Measure E) [μ.IsMulRightInvariant] :
    (μ.comap ee).map oo = μ.restrict (Set.range oo) := by
  let r := (Homeomorph.mulRight (oo 1)).toMeasurableEquiv
  exact map_comap_eq_restrict_of_translate μ (isOpenEmbedding_evenIn P hP).measurableEmbedding r
    (measurePreserving_mul_right μ (oo 1)) (funext (oddIn_eq_mul P hP))

theorem integral_extendOdd (μ : Measure E) [μ.IsMulRightInvariant] (f : P → ℂ) :
    ∫ x, extendOdd (hP := hP) f x ∂μ = ∫ y, f y ∂(μ.comap ee) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.range oo)
      (f := extendOdd (hP := hP) f) (fun _ hx => indicator_of_notMem hx _), ← map_comap_evenIn_oddIn μ,
    (isOpenEmbedding_oddIn P hP).measurableEmbedding.integral_map]
  simp only [extendOdd_oddIn]

end AmbientMeasure

/-- The original twisted action on a torus point viewed in a twist-stable ambient subgroup. -/
def orbitP (t : T) (x : P) : P :=
  ⟨x.val⁻¹ * t.val * (κ).inverseUnits x.val,
    P.mul_mem (P.mul_mem (P.inv_mem x.2) (hTP t.2)) (hP x.val x.2)⟩

theorem hasCompactSupport_twistedOrbit {t : G} (ht : t ∈ K) (hr : Reg ((κ).twistedNorm t))
    (Q : Set G) (hQ : IsCompact Q) :
    IsCompact {x : G | x⁻¹ * t * (κ).inverseUnits x ∈ Q} := by
  have hσ (X : MatrixAlgebra n) : (κ) X () = (1 : Matrix (Fin n) (Fin n) ℂ) * star (X ()) * 1 := by
    rw [compactInvolution_apply_eq_star, one_mul, mul_one]
    rfl
  have ⟨hp, _⟩ := twistedOrbitProper n (κ) 1 (star_one _) hσ {t} isCompact_singleton
    (singleton_subset_iff.mpr ht) (by intro x hx; rwa [mem_singleton_iff.mp hx])
  convert (hp Q hQ).image continuous_fst using 1
  ext x
  constructor
  · intro hx
    exact ⟨(x, t), ⟨rfl, hx⟩, rfl⟩
  · rintro ⟨⟨_, v⟩, ⟨hv, hx⟩, rfl⟩
    rwa [mem_singleton_iff.mp hv] at hx

theorem hasCompactSupport_orbitP (hPc : IsClosed (P : Set G)) {f : P → ℂ} (hf : HasCompactSupport f)
    {t : T} (ht : Reg (t.val * t.val)) : HasCompactSupport (f ∘ orbitP (hP := hP) hTP t) := by
  let Q : Set G := (Subtype.val : P → G) '' tsupport f
  have hQ : IsCompact Q := hf.image continuous_subtype_val
  have hu := (mem_squareTorus.mp t.2).1
  have hr : Reg ((κ).twistedNorm t.val) := (compactTwistedNorm_eq_sq hu).symm ▸ ht
  have hk := hPc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hasCompactSupport_twistedOrbit hu hr Q hQ)
  refine HasCompactSupport.of_support_subset_isCompact hk fun x hx => ?_
  exact ⟨orbitP (hP := hP) hTP t x, subset_tsupport f hx, rfl⟩

theorem extendOdd_conj_evenIn (f : P → ℂ) (t : T) (x : P) :
    extendOdd (hP := hP) f ((ee x)⁻¹ * (ot t).val * ee x) = f (orbitP (hP := hP) hTP t x) := by
  rw [oddT_val, evenIn_conj_oddIn, extendOdd_oddIn]
  rfl

private theorem swap_commutes_oddT (hr : Reg (a * a)) (t : T) : Commute (oo 1) (ot t).val :=
  torusInExtension_mul_comm P hP hr (swapIn_mem_torus (a := a)) (ot t).2

theorem extendOdd_conj_swap_evenIn (hr : Reg (a * a)) (f : P → ℂ) (t : T) (x : P) :
    extendOdd (hP := hP) f ((oo 1 * ee x)⁻¹ * (ot t).val * (oo 1 * ee x)) = f (orbitP (hP := hP) hTP t x) := by
  have he : (oo 1 * ee x)⁻¹ * (ot t).val * (oo 1 * ee x) = (ee x)⁻¹ * (ot t).val * ee x := by
    calc
      _ = (ee x)⁻¹ * ((oo 1)⁻¹ * ((ot t).val * oo 1)) * ee x := by group
      _ = _ := by rw [← (swap_commutes_oddT hTP hr t).eq, inv_mul_cancel_left]
  rw [he, extendOdd_conj_evenIn]

theorem hasCompactSupport_extendOdd_conj (hPc : IsClosed (P : Set G)) (hr : Reg (a * a))
    {f : P → ℂ} (hf : HasCompactSupport f) {t : T} (ht : Reg (t.val * t.val)) :
    HasCompactSupport (fun x => extendOdd (hP := hP) f (x⁻¹ * (ot t).val * x)) := by
  have hs := hasCompactSupport_orbitP (hP := hP) hTP hPc hf ht
  have hc := (isOpenEmbedding_evenIn P hP).continuous
  have ho : Continuous (fun x : P => oo 1 * ee x) := continuous_const.mul hc
  refine HasCompactSupport.of_support_subset_isCompact
    ((hs.image hc).union (hs.image ho)) ?_
  intro x hx
  rcases even_or_odd P hP x with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, subset_tsupport _ (fun he => hx ((extendOdd_conj_evenIn hTP f t y).trans he)), rfl⟩
  · let z : P := ⟨(κ).inverseUnits y.val, hP y.val y.2⟩
    have he : oo y = oo 1 * ee z := oddIn_eq_swap_even y
    rw [he] at hx ⊢
    exact Or.inr ⟨z, subset_tsupport _
      (fun he' => hx ((extendOdd_conj_swap_evenIn hTP hr f t z).trans he')), rfl⟩

section AmbientMeasure

variable [MeasurableSpace ↥P] [BorelSpace ↥P]
variable [MeasurableSpace ↥(liftToExtension P hP)] [BorelSpace ↥(liftToExtension P hP)]

theorem integral_extendOdd_conj (μ : Measure E) [μ.IsHaarMeasure]
    (hPc : IsClosed (P : Set G)) (hr : Reg (a * a)) {f : P → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) {t : T} (ht : Reg (t.val * t.val)) :
    (∫ x, extendOdd (hP := hP) f (x⁻¹ * (ot t).val * x) ∂μ) = (2 : ℝ) • ∫ y, f (orbitP (hP := hP) hTP t y) ∂(μ.comap ee) := by
  let o : P → E := fun y => oo 1 * ee y
  let r := (Homeomorph.mulLeft (oo 1)).toMeasurableEquiv
  have ho : MeasurableEmbedding o := r.measurableEmbedding.comp (isOpenEmbedding_evenIn P hP).measurableEmbedding
  have hc : Set.range o = (Set.range ee)ᶜ := by
    rw [← range_oddIn_eq_compl]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨⟨(κ).inverseUnits y.val, hP y.val y.2⟩, ?_⟩
      rw [oddIn_eq_swap_even]
      congr 2
      apply Subtype.ext
      simp only [compactInverseUnits_apply, star_inv, inv_inv, star_star]
    · rintro ⟨y, rfl⟩
      exact ⟨_, (oddIn_eq_swap_even y).symm⟩
  let F : E → ℂ := fun x => extendOdd (hP := hP) f (x⁻¹ * (ot t).val * x)
  have hi : Integrable F μ := ((continuous_extendOdd (hP := hP) hf).comp
    ((continuous_inv.mul continuous_const).mul continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_extendOdd_conj hTP hPc hr hfc ht)
  have hsplit := measure_eq_even_add_odd μ (isOpenEmbedding_evenIn P hP).measurableEmbedding r
    (measurePreserving_mul_left μ (oo 1)) (rfl : o = r ∘ ee) hc
  change (∫ x, F x ∂μ) = _
  rw [hsplit] at hi
  conv_lhs => rw [hsplit]
  obtain ⟨heI, hoI⟩ := integrable_add_measure.mp hi
  rw [integral_add_measure heI hoI, (isOpenEmbedding_evenIn P hP).measurableEmbedding.integral_map,
    ho.integral_map]
  simp only [F, o, extendOdd_conj_evenIn, extendOdd_conj_swap_evenIn hTP hr, two_smul]

end AmbientMeasure

private theorem oddT_eq_mul (t : T) : ot t = et t * ot 1 :=
  Subtype.ext (oddIn_eq_mul P hP ⟨t.val, hTP t.2⟩)

private theorem range_oddT_eq_compl : Set.range ot = (Set.range et)ᶜ := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩ ⟨s, he⟩
    have he' := congrArg (fun z : H => z.val.val.val.2) he
    change (1 : ℝ) = (oddUnit n t.val).val.2 at he'
    rw [oddUnit_sign] at he'
    norm_num at he'
  · intro h
    exact (evenT_or_oddT P hP hTP z).resolve_left h

variable [MeasurableSpace ↥(squareTorus a)] [BorelSpace ↥(squareTorus a)]
variable [MeasurableSpace ↥(torusInExtension P hP a)] [BorelSpace ↥(torusInExtension P hP a)]

theorem map_comap_evenT_oddT (μ : Measure H) [μ.IsMulRightInvariant] :
    (μ.comap et).map ot = μ.restrict (Set.range ot) := by
  let r := (Homeomorph.mulRight (ot 1)).toMeasurableEquiv
  exact map_comap_eq_restrict_of_translate μ (isOpenEmbedding_evenT hTP).measurableEmbedding r
    (measurePreserving_mul_right μ (ot 1)) (funext (oddT_eq_mul hTP))

theorem measureReal_univ_torusInExtension (μ : Measure H) [μ.IsMulRightInvariant]
    [IsFiniteMeasure (μ.comap et)] : (μ univ).toReal = 2 * ((μ.comap et) univ).toReal := by
  let r := (Homeomorph.mulRight (ot 1)).toMeasurableEquiv
  have he := (isOpenEmbedding_evenT hTP).measurableEmbedding
  have ho := (isOpenEmbedding_oddT hTP).measurableEmbedding
  have hs := measure_eq_even_add_odd μ he r (measurePreserving_mul_right μ (ot 1))
    (funext (oddT_eq_mul hTP)) (range_oddT_eq_compl hTP)
  nth_rw 1 [hs]
  rw [Measure.add_apply, he.map_apply, ho.map_apply, preimage_univ, preimage_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), two_mul]

end Langlands.RealReductive.TwistedWeyl
