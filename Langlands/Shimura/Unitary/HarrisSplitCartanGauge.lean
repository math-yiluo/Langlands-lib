import Langlands.Shimura.Unitary.HarrisEllipticCartanGauge
import Langlands.Shimura.Unitary.HarrisSiegelBoostAction
import Langlands.Shimura.Unitary.HarrisSplitCartanCoordinates
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Batteries.Tactic.OpenPrivate

/-! # Row phases and logarithmic height for the left split Cartan action -/

noncomputable section

open Filter Function Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator Topology

set_option autoImplicit false

namespace Langlands.Shimura

open private siegelMatrix_mulVec_apply from Langlands.Shimura.Unitary.HarrisBallSiegelMeasure
open private siegel_mulVec_boost from Langlands.Shimura.Unitary.HarrisSiegelBoostAction

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 2)
local notation "first" => (0 : Fin N)
local notation "last" => Fin.last (r + 1)
local notation "E" => (I → Fin N → ℝ)
local notation "A" => Matrix (Fin N) (Fin N) ℂ
local notation "M" => (I → A)
local notation "G" => HarrisUnitaryGroup N I d
local notation "v" => harrisUnitaryMatrix (n := r + 2) (I := I) (d := d)
local notation "τ" => harrisSplitCartan r I d
local notation "P" => harrisSplitCartanPhases (r := r) d
local notation "Angle" => Ioo (-(Real.pi / 2)) (Real.pi / 2)

private def splitPivotReadout (j : I) (i k : Fin N) : M →ₗ[ℝ] ℂ where
  toFun x := ((if j = d then harrisSiegelMatrix r else 1) * x j) i k
  map_add' x y := by
    change ((if j = d then harrisSiegelMatrix r else 1) * (x j + y j)) i k = _
    rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' t x := by
    change ((if j = d then harrisSiegelMatrix r else 1) * (t • x j)) i k = _
    rw [Matrix.mul_smul, Matrix.smul_apply]
    rfl

private def splitPivotEntry (g : G) (j : I) (i k : Fin N) : ℂ :=
  splitPivotReadout (d := d) j i k (v g)

omit [Fintype I] in
private theorem splitPivotEntry_last (g : G) (k : Fin N) :
    splitPivotEntry g d last k = v g d last k - v g d first k := by
  have h : splitPivotEntry g d last k = (harrisSiegelMatrix r *ᵥ fun l => v g d l k) last := by
    simp only [splitPivotEntry, splitPivotReadout, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  rw [h, siegelMatrix_mulVec_apply]
  simp [(harrisWitt_indices_ne r).symm]

private theorem continuous_splitPivotEntry (j : I) (i k : Fin N) :
    Continuous (fun g : G => splitPivotEntry g j i k) :=
  (splitPivotReadout (d := d) j i k).continuous_of_finiteDimensional.comp
    (Units.continuous_val.comp continuous_subtype_val)

omit [Fintype I] in
private theorem exists_splitPivotEntry_ne_zero (g : G) (j : I) (i : Fin N) :
    ∃ k : Fin N, splitPivotEntry g j i k ≠ 0 := by
  let a : A := if j = d then harrisSiegelMatrix r else 1
  have ha : IsUnit a := by
    by_cases hj : j = d
    · simpa only [a, ite_eq_left hj] using
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (harrisSiegelMatrix_det_ne_zero r)))
    · simp [a, hj]
  have hx : IsUnit (a * v g j) := ha.mul (isUnit_harrisUnitaryComponent g j)
  obtain ⟨u, hu⟩ := hx
  by_contra! h
  have hz (k : Fin N) : (u : A) i k = 0 := by
    rw [hu]
    exact h k
  have he := congrArg (fun x : A => x i i) u.mul_inv
  simp [Matrix.mul_apply, hz] at he

private theorem siegel_mulVec_phase (z x : Fin N → ℂ) (hz : z first = z last) (i : Fin N) :
    (harrisSiegelMatrix r *ᵥ (diagonal z *ᵥ x)) i = z i * (harrisSiegelMatrix r *ᵥ x) i := by
  rw [siegelMatrix_mulVec_apply, siegelMatrix_mulVec_apply]
  simp only [mulVec_diagonal]
  by_cases h₁ : i = first
  · subst i
    simp [harrisWitt_indices_ne r, hz, mul_add]
  by_cases h₂ : i = last
  · subst i
    simp [(harrisWitt_indices_ne r).symm, hz, mul_sub]
  · simp [h₁, h₂]

private def splitPivotScale (θ : E) (j : I) (i : Fin N) : ℝ :=
  if j = d ∧ i = last then Real.exp (-θ d first) else 1

omit [Fintype I] in
private theorem splitPivotScale_pos (θ : E) (j : I) (i : Fin N) : 0 < splitPivotScale (d := d) θ j i := by
  unfold splitPivotScale
  split <;> positivity

private theorem splitPivotEntry_left_mul (θ : E) (g : G) (j : I) (i k : Fin N)
    (hi : ¬ (j = d ∧ i = first)) :
    splitPivotEntry (τ θ * g) j i k = (splitPivotScale (d := d) θ j i : ℂ) *
      (Complex.exp ((θ j i : ℂ) * Complex.I) * splitPivotEntry g j i k) := by
  let z (j : I) (l : Fin N) := Complex.exp ((P θ j l : ℂ) * Complex.I)
  let t := θ d first
  let a := harrisBallBoost I d r t
  have hm (j : I) : v (τ θ * g) j = v a j * (diagonal (z j) * v g j) := by
    rw [harrisSplitCartan_eq_boost_mul_elliptic]
    change v a j * v (harrisEllipticCartan N I d (P θ)) j * v g j = _
    rw [mul_assoc, harrisEllipticCartan_matrix]
  have hz : z j i = Complex.exp ((θ j i : ℂ) * Complex.I) := by
    simp [z, harrisSplitCartanPhases_apply, hi]
  rw [← hz]
  by_cases hj : j = d
  · subst j
    have hi' : i ≠ first := fun he => hi ⟨rfl, he⟩
    have hp : z d first = z d last := by
      simp [z, harrisSplitCartanPhases_apply, (harrisWitt_indices_ne r).symm]
    let x (l : Fin N) := v g d l k
    have he : splitPivotEntry (τ θ * g) d i k =
        (harrisSiegelMatrix r *ᵥ (v a d *ᵥ (diagonal (z d) *ᵥ x))) i := by
      simp only [splitPivotEntry, splitPivotReadout, LinearMap.coe_mk, AddHom.coe_mk, hm]
      rfl
    have hx : splitPivotEntry g d i k = (harrisSiegelMatrix r *ᵥ x) i := by
      simp only [splitPivotEntry, splitPivotReadout, LinearMap.coe_mk, AddHom.coe_mk]
      rfl
    rw [he, hx, siegel_mulVec_boost, siegel_mulVec_phase _ _ hp]
    by_cases hlast : i = last
    · simp [hlast, splitPivotScale, t]
    · simp [hi', hlast, splitPivotScale]
  · have hentry (b : G) : splitPivotEntry b j i k = v b j i k := by
      change ((if j = d then harrisSiegelMatrix r else 1) * v b j) i k = _
      rw [ite_eq_right hj, one_mul]
    rw [hentry, hentry, hm, show v a j = 1 from harrisBallBoost_matrix_of_ne t j hj, one_mul,
      Matrix.diagonal_mul]
    simp [splitPivotScale, hj]

omit [Fintype I] in
private theorem split_last_entry_ne_zero (g : G) : splitPivotEntry g d last last ≠ 0 := by
  rw [splitPivotEntry_last]
  let a := v g d
  have h := sum_normSq_col_last (harrisUnitaryMatrix_preserves_signature g)
  have hle : Complex.normSq (a first last) ≤ ∑ j : Fin (r + 1), Complex.normSq (a j.castSucc last) :=
    Finset.single_le_sum (f := fun j : Fin (r + 1) => Complex.normSq (a j.castSucc last))
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ (0 : Fin (r + 1)))
  have hlt : Complex.normSq (a first last) < Complex.normSq (a last last) := by
    change (∑ j : Fin (r + 1), Complex.normSq (a j.castSucc last)) -
      Complex.normSq (a last last) = -1 at h
    linarith
  exact sub_ne_zero.mpr fun he => hlt.ne (congrArg Complex.normSq he.symm)

/-- Half the logarithmic height of the conjugator in Siegel coordinates. -/
def harrisSplitLogHeight (g : G) : ℝ :=
  -Real.log (Complex.normSq (splitPivotEntry g d last last)) / 2

omit [Fintype I] in
/-- The matrix formula for the split gauge equals the logarithmic height of
the image of the origin in the negative-line ball. -/
theorem harrisSplitLogHeight_eq (g : G) :
    harrisSplitLogHeight g =
      (harrisSiegelLogarithmicCoordinates (harrisBallToSiegel (g • harrisBallOrigin (r + 1)).val)).1 := by
  let z := (g • harrisBallOrigin (r + 1)).val
  let a := v g d
  let c := a last last
  let e := splitPivotEntry g d last last
  have he : e ≠ 0 := split_last_entry_ne_zero g
  have hh := sum_normSq_col_last (harrisUnitaryMatrix_preserves_signature g)
  change ∑ j : Fin (r + 1), Complex.normSq (a j.castSucc last) - Complex.normSq c = -1 at hh
  have hc : Complex.normSq c ≠ 0 := ne_of_gt (by
    have hsum : 0 ≤ ∑ j : Fin (r + 1), Complex.normSq (a j.castSucc last) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith)
  have hc' : c ≠ 0 := fun h => hc (by simp [h])
  have hz (j : Fin (r + 1)) : z j = a j.castSucc last / c := by
    unfold z
    rw [harrisBall_smul_val, show (harrisBallOrigin (r + 1)).val = 0 from rfl,
      harrisBallCoordinates_zero_apply]
  have hdiv : 1 - z 0 = e / c := by
    rw [hz, show e = c - a first last from splitPivotEntry_last g last, sub_div, div_self hc']
    rfl
  have hnorm : 1 - harrisBallNormSq z = 1 / Complex.normSq c := by
    unfold harrisBallNormSq
    simp_rw [hz, map_div₀]
    rw [← Finset.sum_div]
    apply (eq_div_iff hc).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hc]
    linarith
  have hden : 1 - z 0 ≠ 0 := by rw [hdiv]; exact div_ne_zero he hc'
  have hSiegel := harrisSiegelHeight_ballToSiegel (z := z) hden
  rw [hdiv, map_div₀, hnorm, ← mul_div_assoc] at hSiegel
  have hheight : harrisSiegelHeight (harrisBallToSiegel z) = (Complex.normSq e)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff (Complex.normSq_pos.mpr he).ne').mpr
      (mul_right_cancel₀ hc ((div_eq_div_iff hc hc).mp hSiegel))
  change -Real.log (Complex.normSq e) / 2 = Real.log (harrisSiegelHeight (harrisBallToSiegel z)) / 2
  rw [hheight, Real.log_inv]

/-- Left multiplication by a split Cartan point translates the logarithmic height. -/
theorem harrisSplitLogHeight_left_mul (θ : E) (g : G) :
    harrisSplitLogHeight (τ θ * g) = harrisSplitLogHeight g + θ d first := by
  have hi : ¬ (d = d ∧ (last : Fin N) = first) := fun h => (harrisWitt_indices_ne r).symm h.2
  rw [harrisSplitLogHeight, harrisSplitLogHeight, splitPivotEntry_left_mul θ g d last last hi]
  have hz : Complex.normSq (Complex.exp ((θ d last : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp only [splitPivotScale, and_self, ite_true, Complex.normSq_mul, hz, one_mul,
    Complex.normSq_ofReal]
  have hg := (Complex.normSq_pos.mpr (split_last_entry_ne_zero g)).ne'
  rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)) hg,
    Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- The selected pivots lie in the open right half-plane in every phase coordinate. -/
def harrisSplitPivotDomain (k : I → Fin N → Fin N) : Set G :=
  {g | ∀ j i, ¬ (j = d ∧ i = first) → 0 < (splitPivotEntry g j i (k j i)).re}

/-- The split coordinate records logarithmic height. The others record pivot phases. -/
def harrisSplitPivotGauge (k : I → Fin N → Fin N) (g : G) : E :=
  fun j i => if j = d ∧ i = first then harrisSplitLogHeight g else (splitPivotEntry g j i (k j i)).arg

/-- The range used for the gauge has a unit interval in the split coordinate. -/
def harrisSplitGaugeBox : Set E :=
  {b | ∀ j i, b j i ∈ if j = d ∧ i = first then Ioo 0 1 else Angle}

/-- The common gauge box has positive parameter volume. -/
theorem harrisSplitGaugeBox_volume_pos : 0 < (volume : Measure E) (harrisSplitGaugeBox (d := d)) := by
  let target (j : I) (i : Fin N) := if j = d ∧ i = first then Ioo (0 : ℝ) 1 else Angle
  have h : harrisSplitGaugeBox (r := r) (d := d) =
      ⋂ j, ⋂ i, (fun b : E => b j i) ⁻¹' target j i := by
    ext b
    simp [harrisSplitGaugeBox, target]
  have ho : IsOpen (harrisSplitGaugeBox (r := r) (d := d)) := by
    rw [h]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
    have ht : IsOpen (target j i) := by
      unfold target
      split <;> exact isOpen_Ioo
    exact ht.preimage ((continuous_apply i).comp (continuous_apply j))
  refine ho.measure_pos volume ⟨fun j i => if j = d ∧ i = first then (1 : ℝ) / 2 else 0, ?_⟩
  intro j i
  change (if j = d ∧ i = first then (1 : ℝ) / 2 else 0) ∈ target j i
  by_cases hi : j = d ∧ i = first
  · norm_num [target, hi]
  · simp only [target, ite_eq_right hi, mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem isOpen_harrisSplitPivotDomain (k : I → Fin N → Fin N) :
    IsOpen (harrisSplitPivotDomain (d := d) k) := by
  have h : harrisSplitPivotDomain (d := d) k =
      ⋂ j, ⋂ i, {g : G | ¬ (j = d ∧ i = first) → 0 < (splitPivotEntry g j i (k j i)).re} := by
    ext g
    simp [harrisSplitPivotDomain]
  rw [h]
  refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
  by_cases hi : j = d ∧ i = first
  · simp [hi]
  · simpa [hi] using isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_splitPivotEntry (d := d) j i (k j i)))

theorem continuous_harrisSplitLogHeight : Continuous (harrisSplitLogHeight : G → ℝ) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have hd : ContinuousAt (fun y : G => Complex.normSq (splitPivotEntry y d last last)) g :=
    (Complex.continuous_normSq.comp (continuous_splitPivotEntry (d := d) d last last)).continuousAt
  exact ((Real.continuousAt_log (Complex.normSq_pos.mpr (split_last_entry_ne_zero g)).ne').comp
    (f := fun y : G => Complex.normSq (splitPivotEntry y d last last)) hd).neg.div_const _

theorem continuousOn_harrisSplitPivotGauge (k : I → Fin N → Fin N) :
    ContinuousOn (harrisSplitPivotGauge (d := d) k) (harrisSplitPivotDomain k) := by
  refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun i => ?_
  intro g hg
  by_cases hi : j = d ∧ i = first
  · simpa only [harrisSplitPivotGauge, ite_eq_left hi] using
      (continuous_harrisSplitLogHeight (d := d) (r := r)).continuousAt.continuousWithinAt
        (s := harrisSplitPivotDomain k) (x := g)
  · simp only [harrisSplitPivotGauge, ite_eq_right hi]
    exact (ContinuousAt.comp (f := fun y : G => splitPivotEntry y j i (k j i))
      (Complex.continuousAt_arg (Or.inl (hg j i hi)))
      (continuous_splitPivotEntry j i (k j i)).continuousAt).continuousWithinAt

private theorem differentiableAt_splitPivot_cayley (g : G) (j : I) (i k : Fin N) :
    DifferentiableAt ℝ (fun x => splitPivotEntry (g * harrisCayleyPoint N I d x) j i k) 0 := by
  have hC : DifferentiableAt ℝ (fun x => v (harrisCayleyPoint N I d x)) 0 := by
    have h₀ := zero_mem_harrisCayleyDomain (n := r + 2) (I := I) (d := d)
    refine (analyticOnNhd_harrisUnitaryMatrix_harrisCayleyPoint _ h₀).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_harrisCayleyDomain.mem_nhds h₀] with x hx
    exact harrisUnitaryMatrix_harrisCayleyPoint hx
  exact (splitPivotReadout (d := d) j i k).toContinuousLinearMap.differentiableAt.comp _ (hC.const_mul (v g))

theorem differentiableAt_harrisSplitPivotGauge_cayley (k : I → Fin N → Fin N)
    (g : G) (hg : g ∈ harrisSplitPivotDomain k) :
    DifferentiableAt ℝ (fun x => harrisSplitPivotGauge k (g * harrisCayleyPoint N I d x)) 0 := by
  refine differentiableAt_pi.mpr fun j => differentiableAt_pi.mpr fun i => ?_
  by_cases hi : j = d ∧ i = first
  · simp only [harrisSplitPivotGauge, ite_eq_left hi, harrisSplitLogHeight]
    have hd := differentiableAt_splitPivot_cayley g d last last
    have hSq (z : ℂ) : DifferentiableAt ℝ Complex.normSq z := by
      change DifferentiableAt ℝ (fun w : ℂ => w.re * w.re + w.im * w.im) z
      exact (Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt).add
        (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt)
    have hcomp : DifferentiableAt ℝ
        (fun x => Complex.normSq (splitPivotEntry (g * harrisCayleyPoint N I d x) d last last)) 0 :=
      (hSq _).comp _ hd
    have hlog := hcomp.log (by
      simpa only [harrisCayleyPoint_zero, mul_one] using (Complex.normSq_pos.mpr (split_last_entry_ne_zero g)).ne')
    simp_rw [div_eq_mul_inv]
    exact hlog.neg.mul_const _
  · simp only [harrisSplitPivotGauge, ite_eq_right hi]
    have hd := differentiableAt_splitPivot_cayley g j i (k j i)
    have he : DifferentiableAt ℝ Complex.arg (splitPivotEntry g j i (k j i)) := by
      have hl := (Complex.hasStrictFDerivAt_log_real (Or.inl (hg j i hi))).differentiableAt
      exact (Complex.imCLM.differentiableAt.comp _ hl).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (Complex.log_im z).symm)
    exact (show DifferentiableAt ℝ Complex.arg _ by
      simpa only [harrisCayleyPoint_zero, mul_one] using he).comp _ hd

private theorem phaseRotation_posScale {z : ℂ} (hz : z ≠ 0) {s c : ℝ} (hc : 0 < c)
    (hs : s + z.arg ∈ Angle) :
    0 < ((c : ℂ) * (Complex.exp ((s : ℂ) * Complex.I) * z)).re ∧
      ((c : ℂ) * (Complex.exp ((s : ℂ) * Complex.I) * z)).arg = s + z.arg := by
  obtain ⟨hr, ha⟩ := phaseRotation_rightHalfPlane hz hs
  constructor
  · simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using mul_pos hc hr
  · rwa [Complex.arg_real_mul _ hc]

theorem eventually_harrisSplitPivotGauge_add (k : I → Fin N → Fin N) (g : G)
    (hg : g ∈ harrisSplitPivotDomain k) :
    ∀ᶠ θ in 𝓝 (0 : E), harrisSplitPivotGauge k (τ θ * g) = harrisSplitPivotGauge k g + θ := by
  let z (j : I) (i : Fin N) := splitPivotEntry g j i (k j i)
  let Q : Set E := ⋂ j, ⋂ i, {θ | ¬ (j = d ∧ i = first) → θ j i + (z j i).arg ∈ Angle}
  have hQ : IsOpen Q := isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => by
    by_cases hi : j = d ∧ i = first
    · simp [hi]
    · have h₁ : Continuous (fun θ : E => θ j) := continuous_apply j
      have h₂ : Continuous (fun x : Fin N → ℝ => x i) := continuous_apply i
      have hc : Continuous (fun _ : E => (z j i).arg) := continuous_const
      have hf : Continuous (fun θ : E => θ j i + (z j i).arg) := (h₂.comp h₁).add hc
      simp only [hi, not_false_eq_true, true_implies]
      exact isOpen_Ioo.preimage hf
  have h₀ : (0 : E) ∈ Q := by
    simp only [Q, mem_iInter, mem_ofPred_eq, Pi.zero_apply, zero_add]
    exact fun j i hi => abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hg j i hi)))
  filter_upwards [hQ.mem_nhds h₀] with θ hθ
  funext j i
  by_cases hi : j = d ∧ i = first
  · obtain ⟨rfl, rfl⟩ := hi
    simp [harrisSplitPivotGauge, harrisSplitLogHeight_left_mul]
  · have hs : θ j i + (z j i).arg ∈ Angle := mem_iInter.mp (mem_iInter.mp hθ j) i hi
    have hp := phaseRotation_posScale (ne_of_apply_ne Complex.re (by
      simpa only [Complex.zero_re] using (hg j i hi).ne')) (splitPivotScale_pos (d := d) θ j i) hs
    simp only [harrisSplitPivotGauge, ite_eq_right hi, Pi.add_apply]
    rw [splitPivotEntry_left_mul θ g j i _ hi, hp.2, add_comm (θ j i)]

/-- Every gauge coordinate in the box is attained by suitable left split Cartan
multiplication and a choice of row pivots. -/
def HarrisSplitPivotCoverageStatement : Prop :=
  ∀ (g : G) (b : E), b ∈ harrisSplitGaugeBox (d := d) →
    ∃ (k : I → Fin N → Fin N) (θ : E), τ θ * g ∈ harrisSplitPivotDomain k ∧
      harrisSplitPivotGauge k (τ θ * g) = b

theorem harrisSplitPivotCoverage : HarrisSplitPivotCoverageStatement (r := r) (I := I) (d := d) := by
  intro g b hb
  choose k hk using exists_splitPivotEntry_ne_zero g
  let θ (j : I) (i : Fin N) := b j i - harrisSplitPivotGauge k g j i
  have hp (j : I) (i : Fin N) (hi : ¬ (j = d ∧ i = first)) :
      0 < (splitPivotEntry (τ θ * g) j i (k j i)).re ∧
        (splitPivotEntry (τ θ * g) j i (k j i)).arg = b j i := by
    have he : θ j i + (splitPivotEntry g j i (k j i)).arg = b j i := by
      simp [θ, harrisSplitPivotGauge, hi]
    have ha : b j i ∈ Angle := by simpa only [ite_eq_right hi] using hb j i
    rw [splitPivotEntry_left_mul θ g j i _ hi, ← he]
    exact phaseRotation_posScale (hk j i) (splitPivotScale_pos (d := d) θ j i) (he ▸ ha)
  refine ⟨k, θ, fun j i hi => (hp j i hi).1, ?_⟩
  funext j i
  by_cases hi : j = d ∧ i = first
  · obtain ⟨rfl, rfl⟩ := hi
    simp [harrisSplitPivotGauge, harrisSplitLogHeight_left_mul, θ]
  · exact (ite_eq_right hi).trans (hp j i hi).2

end Langlands.Shimura
