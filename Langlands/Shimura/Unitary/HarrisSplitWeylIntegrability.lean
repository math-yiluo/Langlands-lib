import Langlands.Shimura.Unitary.HarrisEllipticWeylIntegrability
import Langlands.Shimura.Unitary.HarrisSplitBallOrbitalBound
import Langlands.Shimura.Unitary.HarrisSplitCartanNormalForm
import Langlands.Shimura.Unitary.HarrisSplitWeylImageBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Batteries.Tactic.OpenPrivate

/-! # Weighted Haar integrability on the Harris split conjugacy image -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.BaseChange
open private compactPhasePairs from Langlands.Shimura.Unitary.HarrisEllipticWeightedOrbitalKernel
open private phaseValue ellipticComponent_gap gapProduct_bounded harrisRankOneSquaredHeight_unitPhase
  from Langlands.Shimura.Unitary.HarrisEllipticWeylIntegrability
open private secondCountableTopology_harrisBallGroup from Langlands.Shimura.Unitary.HarrisBallTrivialization

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "N" => (r + 2)
local notation "G" => HarrisUnitaryGroup N I d
local notation "K" => harrisUnitaryCompact N I d
local notation "E" => (I → Fin N → ℝ)
local notation "B" => HarrisNegativeBall (r + 1)
local notation "σ" => (harrisBallSection I d : B → G)
local notation "τ" => harrisSplitCartan r I d
local notation "D" => harrisUnitaryAbsoluteDiscriminant
local notation "H" => harrisRankOneSquaredHeight
local notation "W" => harrisSplitConjugatorWindow (r := r) (I := I) (d := d)
local notation "BW" => harrisSplitBallHeightWindow r

omit [Fintype I] in
private theorem harrisSplitConjugatorWindow_section (b : B) (k : K) :
    σ b * (k : G) ∈ W ↔ b.val ∈ BW := by
  have hk : (k : G) • harrisBallOrigin (r + 1) = harrisBallOrigin (r + 1) := by
    let g : G := k
    have hp : g ∈ K := k.2
    rwa [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff] at hp
  show harrisSplitLogHeight (σ b * (k : G)) ∈ Ioo (0 : ℝ) 1 ↔ b.val ∈ BW
  rw [harrisSplitLogHeight_eq, mul_smul, hk, harrisBallSection_smul_origin]
  rfl

private theorem splitSectionHeight (a : E) (u : Fin r → ℂ) {c : ℂ} (hc : ‖c‖ = 1)
    (ha : harrisUnitaryMatrix (τ a) d = c • harrisSplitBallNormalMatrix u (a d 0)) (b : B) :
    H (harrisUnitaryComponent d ((σ b)⁻¹ * τ a * σ b)) =
      H (harrisSplitBallConjugate u (a d 0) b.val) := by
  have hb : harrisUnitaryComponent d (σ b) = ballReflection b.val := by
    change harrisUnitaryMatrix (σ b) d = _
    rw [harrisUnitaryMatrix_harrisBallSection, harrisBallSectionMatrices_self]
  have he : harrisUnitaryComponent d (τ a) = c • harrisSplitBallNormalMatrix u (a d 0) := ha
  rw [harrisBallSection_inv, map_mul, map_mul, hb, he, Matrix.mul_smul, Matrix.smul_mul,
    harrisRankOneSquaredHeight_unitPhase hc]
  rfl

private theorem compact_phase_gaps_le {n : ℕ} (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    harrisCompactPhaseGapProduct u ≤ (2 : ℝ) ^ (compactPhasePairs n).card := by
  unfold harrisCompactPhaseGapProduct
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => by
    simpa [hu, one_add_one_eq_two] using norm_sub_le (u p.1) (u p.2)

private theorem splitComponent_gap_away (a : E) (j : I) (hj : j ≠ d) :
    Real.sqrt ‖weylDiscriminant (harrisUnitaryComponentUnit (τ a) j)‖ =
      harrisCompactPhaseGapProduct (phaseValue (harrisSplitCartanPhases d a) j) := by
  let t := harrisEllipticCartan N I d (harrisSplitCartanPhases d a)
  have he : harrisUnitaryComponentUnit (τ a) j = harrisUnitaryComponentUnit t j := by
    apply Units.ext
    change harrisUnitaryMatrix (τ a) j = harrisUnitaryMatrix t j
    rw [harrisSplitCartan_eq_boost_mul_elliptic]
    change harrisUnitaryMatrix (harrisBallBoost I d r (a d 0)) j * harrisUnitaryMatrix t j = _
    rw [harrisBallBoost_matrix_of_ne _ _ hj, one_mul]
  rw [he]
  exact ellipticComponent_gap (harrisSplitCartanPhases d a) j

variable [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]

/-- The windowed split orbital height bound decays integrably in the split
parameter after multiplication by the square-root Weyl discriminant. -/
theorem exists_harrisSplitOrbitalBound (μ : Measure G) [μ.IsHaarMeasure] (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ a : E, 0 < a d 0 →
      ENNReal.ofReal (Real.sqrt (D (τ a))) *
        (∫⁻ g in W, harrisUnitaryHeightWeight (-(((r : ℝ) + 1 + η) / 2)) (g⁻¹ * τ a * g) ∂μ) ≤
      C * ENNReal.ofReal (Real.cosh (a d 0) ^ (-η)) := by
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : CompactSpace K := compactSpace_harrisUnitaryCompact N I d
  let ν : Measure K := Measure.haar
  obtain ⟨α, _, hα⟩ := exists_harrisBallHaar_lintegral μ ν
  obtain ⟨L, hLpos, hL⟩ := harrisSplitBallOrbitalBound r η hη
  let Q := (2 : ℝ) ^ ((compactPhasePairs r).card + (compactPhasePairs N).card * (Finset.univ.erase d).card)
  let C := (α : ℝ≥0∞) * ν univ * ENNReal.ofReal Q
  have hν : ν univ < ∞ := isCompact_univ.measure_lt_top
  refine ⟨C * ENNReal.ofReal L, ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hν) ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top, fun a ha => ?_⟩
  let t := τ a
  let s := a d 0
  let p := -(((r : ℝ) + 1 + η) / 2)
  obtain ⟨u, hu, ⟨c, hc, hmat⟩, hgap⟩ := harrisSplitCartanNormalForm a ha.le
  let q := (2 * Real.sinh s) * ∏ i, (2 * (Real.cosh s - (u i).re))
  have hq : 0 ≤ q := mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr ha.le))
    (Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num)
      (sub_nonneg.mpr ((Complex.re_le_norm _).trans ((hu i).trans_le (Real.one_le_cosh _)))))
  have hD : Real.sqrt (D t) ≤ q * Q := by
    unfold harrisUnitaryAbsoluteDiscriminant
    rw [Real.sqrt_prod _ (fun j _ => norm_nonneg _), ← Finset.mul_prod_erase _ _ (Finset.mem_univ d), hgap,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    have ho (j : I) (hj : j ∈ Finset.univ.erase d) :
        Real.sqrt ‖weylDiscriminant (harrisUnitaryComponentUnit t j)‖ ≤ (2 : ℝ) ^ (compactPhasePairs N).card := by
      rw [splitComponent_gap_away a j (Finset.ne_of_mem_erase hj)]
      exact gapProduct_bounded (harrisSplitCartanPhases d a) j
    have hprod := Finset.prod_le_prod₀ (s := Finset.univ.erase d)
      (fun j _ => Real.sqrt_nonneg ‖weylDiscriminant (harrisUnitaryComponentUnit t j)‖) ho
    have hpos : 0 ≤ ∏ j ∈ Finset.univ.erase d,
        Real.sqrt ‖weylDiscriminant (harrisUnitaryComponentUnit t j)‖ :=
      Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have he := mul_le_mul (compact_phase_gaps_le u hu) hprod hpos (by positivity)
    simpa only [Q, Finset.prod_const, ← pow_mul, ← pow_add] using he
  let F (z : Fin (r + 1) → ℂ) := ENNReal.ofReal (H (harrisSplitBallConjugate u s z) ^ p)
  let f (g : G) := harrisUnitaryHeightWeight p (g⁻¹ * t * g)
  have hf : Measurable f := (measurable_harrisUnitaryHeightWeight p).comp
    ((continuous_id.inv.mul continuous_const).mul continuous_id).measurable
  have hW : MeasurableSet W := isOpen_harrisSplitConjugatorWindow.measurableSet
  have hfSection (b : B) : f (σ b) = F b.val :=
    congrArg (fun x : ℝ => ENNReal.ofReal (x ^ p)) (splitSectionHeight a u hc hmat b)
  have hF (b : B) (k : K) : (W).indicator f (σ b * (k : G)) = (BW).indicator F b.val := by
    have he : f (σ b * (k : G)) = F b.val := by
      change harrisUnitaryHeightWeight p ((σ b * (k : G))⁻¹ * t * (σ b * (k : G))) = _
      rw [show (σ b * (k : G))⁻¹ * t * (σ b * (k : G)) =
        (k : G)⁻¹ * ((σ b)⁻¹ * t * σ b) * (k : G) by group, harrisUnitaryHeightWeight_compact_conj]
      exact hfSection b
    by_cases h : b.val ∈ BW
    · rw [indicator_of_mem ((harrisSplitConjugatorWindow_section b k).mpr h), indicator_of_mem h, he]
    · rw [indicator_of_notMem (fun hm => h ((harrisSplitConjugatorWindow_section b k).mp hm)),
        indicator_of_notMem h]
  have hm : Measurable (fun b : B => (BW).indicator F b.val) := by
    have he : (fun b : B => (BW).indicator F b.val) = (W).indicator f ∘ σ := by
      funext b
      simpa only [Subgroup.coe_one, mul_one, Function.comp_apply] using (hF b 1).symm
    rw [he]
    exact (hf.indicator hW).comp continuous_harrisBallSection.measurable
  have hball : (∫⁻ b : B, (BW).indicator F b.val ∂ballMeasureOnSubtype (r + 1)) =
      ∫⁻ b in BW, F b ∂ballMeasure (r + 1) := by
    rw [ballMeasureOnSubtype, lintegral_subtype_comap measurableSet_harrisNegativeBallSet,
      Measure.restrict_eq_self_of_ae_mem ae_mem_harrisNegativeBallSet,
      lintegral_indicator measurableSet_harrisSplitBallHeightWindow]
  have hdis : ∫⁻ g in W, f g ∂μ = (α : ℝ≥0∞) * (ν univ * ∫⁻ b in BW, F b ∂ballMeasure (r + 1)) := by
    rw [← lintegral_indicator hW, hα _ (hf.indicator hW)]
    change (α : ℝ≥0∞) * (∫⁻ b, ∫⁻ k, (W).indicator f (σ b * (k : G)) ∂ν ∂ballMeasureOnSubtype (r + 1)) = _
    simp_rw [hF, lintegral_const]
    rw [show (fun b : B => (BW).indicator F b.val * ν univ) = fun b => ν univ * (BW).indicator F b.val from
      funext fun _ => mul_comm _ _, lintegral_const_mul _ hm, hball]
  change ENNReal.ofReal (Real.sqrt (D t)) * (∫⁻ g in W, f g ∂μ) ≤ _
  rw [hdis]
  calc
    _ ≤ ENNReal.ofReal (q * Q) * ((α : ℝ≥0∞) * (ν univ * ∫⁻ b in BW, F b ∂ballMeasure (r + 1))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hD) le_rfl
    _ = C * (ENNReal.ofReal q * ∫⁻ b in BW, F b ∂ballMeasure (r + 1)) := by
      rw [ENNReal.ofReal_mul hq]
      dsimp only [C]
      ac_rfl
    _ ≤ C * ENNReal.ofReal (L * Real.cosh s ^ (-η)) := mul_le_mul' le_rfl (hL u s hu ha)
    _ = _ := by
      rw [ENNReal.ofReal_mul hLpos.le]
      dsimp only [C, s]
      ac_rfl

private theorem continuous_cosh_rpow (p : ℝ) : Continuous (fun t : ℝ => Real.cosh t ^ p) :=
  Real.continuous_cosh.rpow_const (fun t => Or.inl (Real.cosh_pos t).ne')

private theorem integrableOn_cosh_decay (η : ℝ) (hη : 0 < η) :
    IntegrableOn (fun t : ℝ => Real.cosh t ^ (-η)) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -η) (by linarith) 0).const_mul ((2 : ℝ) ^ η)
  refine h.mono' (continuous_cosh_rpow (-η)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have hc : Real.exp t / 2 ≤ Real.cosh t := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have hd : 0 < Real.exp t / 2 := div_pos (Real.exp_pos _) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.cosh_pos t).le _)]
  calc
    _ ≤ (Real.exp t / 2) ^ (-η) := Real.rpow_le_rpow_of_nonpos hd hc (by linarith)
    _ = _ := by
      rw [Real.div_rpow (Real.exp_nonneg _) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        div_inv_eq_mul, ← Real.exp_mul, mul_comm t (-η), mul_comm]

omit [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) I d)] in
private theorem lintegral_splitParameter_decay (η : ℝ) (hη : 0 < η) :
    (∫⁻ a in harrisSplitRegularParameters r I d, ENNReal.ofReal (Real.cosh (a d 0) ^ (-η))) < ∞ := by
  let J := Icc (-(2 * Real.pi)) (2 * Real.pi)
  let f (j : I) (i : Fin N) := if j = d ∧ i = 0 then
    (Ioi 0).indicator (fun t : ℝ => Real.cosh t ^ (-η)) else J.indicator (fun _ => (1 : ℝ))
  let F (a : E) : ℝ := ∏ j, ∏ i, f j i (a j i)
  have hf (j : I) (i : Fin N) : Integrable (f j i) := by
    by_cases hi : j = d ∧ i = 0
    · simp only [f, ite_eq_left hi, integrable_indicator_iff measurableSet_Ioi]
      exact integrableOn_cosh_decay η hη
    · have hJ : MeasurableSet J := measurableSet_Icc
      simp only [f, ite_eq_right hi, integrable_indicator_iff hJ]
      exact integrableOn_const (C := (1 : ℝ)) isCompact_Icc.measure_lt_top.ne
  have hF : Integrable F := Integrable.fintype_prod fun j => Integrable.fintype_prod (hf j)
  refine lt_of_le_of_lt ?_ hF.hasFiniteIntegral
  refine (setLIntegral_mono' isOpen_harrisSplitRegularParameters.measurableSet (g := fun a => ‖F a‖ₑ)
    fun a ha => ?_).trans (setLIntegral_le_lintegral _ _)
  have hv (j : I) (i : Fin N) (hi : ¬ (j = d ∧ i = 0)) : f j i (a j i) = 1 := by
    have ha' := ha.1 j i
    rw [ite_eq_right hi] at ha'
    exact (congrFun (ite_eq_right hi) _).trans (indicator_of_mem (Ioo_subset_Icc_self ha') _)
  have hz : f d 0 (a d 0) = Real.cosh (a d 0) ^ (-η) := by
    have ha' : a d (0 : Fin N) ∈ Ioi (0 : ℝ) := by simpa using ha.1 d (0 : Fin N)
    simpa [f] using (indicator_of_mem ha' (fun t : ℝ => Real.cosh t ^ (-η)))
  have he : F a = Real.cosh (a d 0) ^ (-η) := by
    unfold F
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ d),
      show (∏ j ∈ Finset.univ.erase d, ∏ i : Fin N, f j i (a j i)) = 1 from
        Finset.prod_eq_one fun j hj => Finset.prod_eq_one fun i _ => hv j i (fun h => (Finset.ne_of_mem_erase hj) h.1),
      mul_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), hz,
      show (∏ i ∈ Finset.univ.erase (0 : Fin N), f d i (a d i)) = 1 from
        Finset.prod_eq_one fun i hi => hv d i (fun h => (Finset.ne_of_mem_erase hi) h.2), mul_one]
  rw [he, Real.enorm_eq_ofReal (Real.rpow_nonneg (Real.cosh_pos _).le _)]

/-- On the regular split conjugacy image, the height power divided by the
square root of the Weyl discriminant has finite Haar integral. -/
def HarrisSplitWeylIntegrabilityStatement : Prop :=
  have := ‹BorelSpace (HarrisUnitaryGroup (r + 2) I d)›;
  ∀ (μ : Measure G), μ.IsHaarMeasure → ∀ η : ℝ, 0 < η →
    (∫⁻ y in harrisSplitRegularImage r I d,
      harrisUnitaryWeylWeight (-(((r : ℝ) + 1 + η) / 2)) y ∂μ) < ∞

theorem harrisSplitWeylIntegrability : HarrisSplitWeylIntegrabilityStatement (r := r) (I := I) (d := d) := by
  intro μ hμ η hη
  let : μ.IsHaarMeasure := hμ
  let : SecondCountableTopology G := secondCountableTopology_harrisBallGroup
  let : LocallyCompactSpace G := locallyCompactSpace_harrisUnitaryGroup
  let P := harrisSplitRegularParameters r I d
  let p := -(((r : ℝ) + 1 + η) / 2)
  let f : G → ℝ≥0∞ := harrisUnitaryWeylWeight p
  let J (x : G × E) := ENNReal.ofReal (D (τ x.2)) * f (x.1⁻¹ * τ x.2 * x.1)
  let L (a : E) := ENNReal.ofReal (Real.cosh (a d 0) ^ (-η))
  have hf : Measurable f := measurable_harrisUnitaryWeylWeight p
  have hτ : Continuous (τ : E → G) := continuous_harrisSplitCartan
  have hJ : Measurable J :=
    (continuous_harrisUnitaryAbsoluteDiscriminant.comp (hτ.comp continuous_snd)).measurable.ennreal_ofReal.mul
      (hf.comp ((continuous_fst.inv.mul (hτ.comp continuous_snd)).mul continuous_fst).measurable)
  have hL : Measurable L := ((continuous_cosh_rpow (-η)).comp
    ((continuous_apply (0 : Fin N)).comp (continuous_apply d))).measurable.ennreal_ofReal
  obtain ⟨C, hC₀, hC⟩ := exists_harrisSplitOrbitalBound μ η hη
  have hP : (∫⁻ a in P, L a) < ∞ := lintegral_splitParameter_decay η hη
  have hJfin : (∫⁻ x in W ×ˢ P, J x ∂μ.prod volume) < ∞ := by
    rw [setLIntegral_prod_symm J hJ.aemeasurable]
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC₀ hP)
    rw [← lintegral_const_mul _ hL]
    refine setLIntegral_mono' isOpen_harrisSplitRegularParameters.measurableSet fun a ha => ?_
    have hJ' (g : G) : J (g, a) =
        ENNReal.ofReal (Real.sqrt (D (τ a))) * harrisUnitaryHeightWeight p (g⁻¹ * τ a * g) :=
      harrisUnitaryWeylWeight_mul_discriminant p g (τ a) ha.2
    simp_rw [hJ']
    have hg : Measurable (fun g : G => harrisUnitaryHeightWeight p (g⁻¹ * τ a * g)) :=
      (measurable_harrisUnitaryHeightWeight p).comp
        ((continuous_id.inv.mul continuous_const).mul continuous_id).measurable
    rw [lintegral_const_mul _ hg]
    exact hC a (by simpa using ha.1 d (0 : Fin N))
  have hb : (0 : ℝ≥0∞) < (volume : Measure E) (harrisSplitGaugeBox (d := d)) :=
    harrisSplitGaugeBox_volume_pos
  have hi := harrisSplitWeylImageBound μ hμ f hf
  have hprod := hi.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hJfin)
  exact (ENNReal.mul_lt_top_iff.mp hprod).elim And.left (fun h => h.elim
    (fun h₀ => h₀.symm ▸ ENNReal.zero_lt_top) (fun hb₀ => (hb.ne' hb₀).elim))

end Langlands.Shimura
