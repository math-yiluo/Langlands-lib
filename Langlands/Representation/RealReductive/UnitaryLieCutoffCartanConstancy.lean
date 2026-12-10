import Langlands.Analysis.CoordinateGermJetBounds
import Langlands.Representation.RealReductive.UnitaryCartanCharacteristicDegree
import Langlands.Representation.RealReductive.UnitaryLieCartanCharacteristicEquations
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffDilation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local constancy of the cutoff on the Cartan
-/

open Filter Function Langlands.Analysis Langlands.Shimura MeasureTheory MeasureTheory.Measure
open MvPolynomial Set
open scoped BigOperators Classical ContDiff Distributions Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Idx" => ι × Fin n
local notation "deg" => unitaryLieCollisionDegree ι n
local notation "ScalarTests" => TestFunction (E := ℝ) ⊤ ℂ ⊤

local instance : DecidableEq Idx := fun _ _ => Classical.propDecidable _

open SmoothComplexGerm (ofFun)
open private contDiff_lieVandermonde from
  Langlands.Representation.RealReductive.UnitaryLieWeightedQuadraticRadial

omit [Fintype ι] in
private theorem wordSymbol_isHomogeneous {k : ℕ} (a : Fin k → Idx) :
    (coordinateWordMonomial a).IsHomogeneous k := by
  induction k with
  | zero =>
    simpa [coordinateWordMonomial] using (isHomogeneous_one (σ := Idx) (R := ℂ))
  | succ k ih =>
    rw [coordinateWordMonomial, List.ofFn_succ, List.map_cons, List.prod_cons]
    simpa only [Nat.add_comm 1 k, coordinateWordMonomial] using
      (isHomogeneous_X ℂ (a 0)).mul (ih fun i => a i.succ)

private theorem eq_of_coordinate_components {k : ℕ}
    {T S : ContinuousMultilinearMap ℝ (fun _ : Fin k => Angles) ℂ}
    (h : ∀ a : Fin k → Idx, T (fun i => Pi.single (a i) 1) = S (fun i => Pi.single (a i) 1)) :
    T = S := by
  apply sub_eq_zero.mp
  have hb : ∀ a : Fin k → Idx, ‖(T - S) (fun i => Pi.single (a i) 1)‖ ≤ (0 : ℝ) := by
    intro a
    simp [h a]
  exact norm_le_zero_iff.mp (by simpa using
    opNorm_le_card_mul_of_coordinate_bound (T - S) le_rfl hb)

private theorem iteratedFDeriv_succ_eq_zero_of_characteristicIdeal
    {f : Angles → ℂ} {x : Angles} (hf : ContDiffAt ℝ ∞ f x)
    (hI : unitaryCartanCharacteristicIdeal ι n ≤ coordinateGermAnnihilator x (ofFun hf)) :
    iteratedFDeriv ℝ (deg + 1) f x = 0 := by
  apply eq_of_coordinate_components
  intro a
  have hP := mem_unitaryCartanCharacteristicIdeal_of_degree_gt (Nat.lt_succ_self deg)
    (wordSymbol_isHomogeneous a)
  have hzero := mem_coordinateGermAnnihilator.mp (hI hP)
  rw [← eval_coordinateGermDifferential_ofFn hf a, hzero, map_zero, zero_apply]

private theorem eval_wordSymbol_eq_mul_top {f : Angles → ℂ} {x : Angles}
    (hf : ContDiffAt ℝ ∞ f x)
    (hI : unitaryCartanCharacteristicIdeal ι n ≤ coordinateGermAnnihilator x (ofFun hf))
    (a : Fin deg → Idx) {c : ℂ}
    (h : coordinateWordMonomial a - c • unitaryCartanTopSymbol ∈ unitaryCartanCharacteristicIdeal ι n) :
    iteratedFDeriv ℝ deg f x (fun i => Pi.single (a i) 1) =
      c * SmoothComplexGerm.eval x (coordinateGermDifferential x unitaryCartanTopSymbol (ofFun hf)) := by
  have he := mem_coordinateGermAnnihilator.mp (hI h)
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at he
  rw [← eval_coordinateGermDifferential_ofFn hf a, he, Algebra.smul_def, map_mul,
    ← SmoothComplexGerm.ofFun_const, SmoothComplexGerm.eval_ofFun]

private theorem exists_iteratedFDeriv_eq_smul_of_characteristicIdeal
    {f g : Angles → ℂ} {x : Angles} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hIf : unitaryCartanCharacteristicIdeal ι n ≤ coordinateGermAnnihilator x (ofFun hf))
    (hIg : unitaryCartanCharacteristicIdeal ι n ≤ coordinateGermAnnihilator x (ofFun hg))
    (hgjet : iteratedFDeriv ℝ deg g x ≠ 0) :
    ∃ c : ℂ, iteratedFDeriv ℝ deg f x = c • iteratedFDeriv ℝ deg g x := by
  let fTop := SmoothComplexGerm.eval x (coordinateGermDifferential x unitaryCartanTopSymbol (ofFun hf))
  let gTop := SmoothComplexGerm.eval x (coordinateGermDifferential x unitaryCartanTopSymbol (ofFun hg))
  have hgTop : gTop ≠ 0 := by
    intro hz
    apply hgjet
    apply eq_of_coordinate_components
    intro a
    obtain ⟨b, hb⟩ := exists_unitaryCartanTopRemainder (wordSymbol_isHomogeneous a)
    rw [eval_wordSymbol_eq_mul_top hg hIg a hb, zero_apply]
    change b * gTop = 0
    rw [hz, mul_zero]
  refine ⟨fTop / gTop, eq_of_coordinate_components fun a => ?_⟩
  obtain ⟨b, hb⟩ := exists_unitaryCartanTopRemainder (wordSymbol_isHomogeneous a)
  rw [_root_.smul_apply, eval_wordSymbol_eq_mul_top hf hIf a hb,
    eval_wordSymbol_eq_mul_top hg hIg a hb]
  change b * fTop = (fTop / gTop) * (b * gTop)
  field_simp

private theorem eventuallyEq_iteratedFDeriv_of_succ_eq_zero
    {U : Set Angles} (hU : IsOpen U) {f : Angles → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hzero : ∀ x ∈ U, iteratedFDeriv ℝ (deg + 1) f x = 0) {x : Angles} (hx : x ∈ U) :
    iteratedFDeriv ℝ deg f =ᶠ[𝓝 x] fun _ => iteratedFDeriv ℝ deg f x := by
  have hd : DifferentiableOn ℝ (iteratedFDeriv ℝ deg f) U := fun y hy =>
    (((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := (1 : ℕ∞ω))
      (by simp)).differentiableAt_one).differentiableWithinAt
  have hD : EqOn (fderiv ℝ (iteratedFDeriv ℝ deg f)) 0 U := by
    intro y hy
    rw [fderiv_iteratedFDeriv, comp_apply, hzero y hy, LinearIsometryEquiv.map_zero, Pi.zero_apply]
  have h := hU.isOpen_inter_preimage_of_fderiv_eq_zero hd hD {iteratedFDeriv ℝ deg f x}
  have hh : ∀ᶠ y in 𝓝 x, y ∈ U ∩ iteratedFDeriv ℝ deg f ⁻¹' {iteratedFDeriv ℝ deg f x} :=
    h.mem_nhds ⟨hx, rfl⟩
  exact hh.mono fun _ hy => hy.2

private theorem iteratedFDeriv_radial_of_posHomogeneous (k : ℕ)
    {U : Set Angles} (hU : IsOpen U) {f : Angles → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {x : Angles} (hx : x ∈ U) (hscale : ∀ s : ℝ, 0 < s → f (s • x) = s ^ k • f x) :
    iteratedFDeriv ℝ k f x (fun _ => x) = (k.factorial : ℝ) • f x := by
  let L : ℝ →L[ℝ] Angles := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have hL : L (1 : ℝ) ∈ U := by simpa [L] using hx
  have ht := hU.preimage L.continuous
  have hfat := hf.contDiffAt (hU.mem_nhds hL)
  have hc : ContDiffAt ℝ ∞ (f ∘ L) 1 := hfat.comp _ L.contDiff.contDiffAt
  have hcomp := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn ht.uniqueDiffOn hL
    (by simp : (k : ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ht.uniqueDiffOn (hc.of_le (by simp)) hL,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hfat.of_le (by simp)) hL] at hcomp
  have hnear : f ∘ L =ᶠ[𝓝 (1 : ℝ)] fun s => s ^ k • f x := by
    have hpos : ∀ᶠ s in 𝓝 (1 : ℝ), s ∈ Ioi (0 : ℝ) :=
      isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr zero_lt_one)
    exact hpos.mono fun s hs => hscale s hs
  have he := (hnear.iteratedDeriv k).eq_of_nhds
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp] at he
  have hpow : iteratedDeriv k (fun s : ℝ => s ^ k • f x) 1 = (k.factorial : ℝ) • f x := by
    rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_pow]
    simp [Nat.descFactorial_self]
  rw [hpow] at he
  simpa [L] using he

private theorem unitaryWeightedCutoffTrace_smul
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {η : Angles} (hη : η ∈ unitaryLieRegularPositiveTraceAngles p)
    {s : ℝ} (hs : 0 < s) :
    unitaryWeightedCutoffTrace μ w cutoff (s • η) =
      s ^ deg • unitaryWeightedCutoffTrace μ w cutoff η := by
  have hp := hη.2
  change unitaryLieNegativeTraceCovector (torusAngleMap ι n η) ∈ unitaryLiePositiveDualCone p at hp
  simp only [unitaryWeightedCutoffTrace, unitaryWeightedCartanRestriction,
    unitaryLieChamberCutoffTraceFunction, comp_apply, map_smul, unitaryLieVandermonde_smul,
    unitaryLieChamberCutoffTransform_smul μ w hw hθ cutoff _ hp hs, smul_mul_assoc]

/-- The unweighted cutoff transform at a diagonal trace parameter. -/
def unitaryLieCartanCutoffTrace (μ : Measure G) [IsHaarMeasure μ]
    (w : UnitaryWeylGroup ι n) (cutoff : ScalarTests) (η : Angles) : ℂ :=
  unitaryLieChamberCutoffTraceFunction μ w cutoff (torusAngleMap ι n η)

/-- On the regular positive trace-parameter domain the Cartan cutoff
    is locally constant. -/
theorem eventuallyEq_unitaryLieCartanCutoffTrace
    (μ : Measure G) [IsHaarMeasure μ] (w : UnitaryWeylGroup ι n)
    {θ : Angles} (hw : θ ∈ unitaryLieAngleChamber w) (hθ : θ ∈ unitaryLiePositiveAngles p)
    (cutoff : ScalarTests) {η : Angles} (hη : η ∈ unitaryLieRegularPositiveTraceAngles p) :
    unitaryLieCartanCutoffTrace μ w cutoff =ᶠ[𝓝 η]
      fun _ => unitaryLieCartanCutoffTrace μ w cutoff η := by
  let U := unitaryLieRegularPositiveTraceAngles (n := n) p
  let f := unitaryWeightedCutoffTrace μ w cutoff
  let V := unitaryLieVandermonde (ι := ι) (n := n)
  have hU : IsOpen U := isOpen_unitaryLieRegularPositiveTraceAngles p
  have hf : ContDiffOn ℝ ∞ f U := contDiffOn_unitaryWeightedCutoffTrace μ w hw hθ cutoff
  have hV : ContDiffOn ℝ ∞ V U := contDiff_lieVandermonde.contDiffOn
  have hIf (x : Angles) (hx : x ∈ U) :=
    unitaryCartanCharacteristicIdeal_le_cutoffAnnihilator μ w hw hθ cutoff hx
  have hIV (x : Angles) (hx : x ∈ U) :=
    unitaryCartanCharacteristicIdeal_le_vandermondeAnnihilator hx.1
  have hfjet := eventuallyEq_iteratedFDeriv_of_succ_eq_zero hU hf
    (fun x hx => iteratedFDeriv_succ_eq_zero_of_characteristicIdeal _ (hIf x hx)) hη
  have hVjet := eventuallyEq_iteratedFDeriv_of_succ_eq_zero hU hV
    (fun x hx => iteratedFDeriv_succ_eq_zero_of_characteristicIdeal _ (hIV x hx)) hη
  have hVradial (x : Angles) (hx : x ∈ U) :=
    iteratedFDeriv_radial_of_posHomogeneous deg hU hV hx (fun s _ => unitaryLieVandermonde_smul s x)
  have hfact : (Nat.factorial deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hVnz (x : Angles) (hx : x ∈ U) : V x ≠ 0 :=
    (mem_unitaryLieRegularAngles_iff_vandermonde_ne_zero x).mp hx.1
  have hVtop : iteratedFDeriv ℝ deg V η ≠ 0 := by
    intro hz
    have h := hVradial η hη
    rw [hz, zero_apply] at h
    exact (smul_ne_zero hfact (hVnz η hη)) h.symm
  obtain ⟨c, hc⟩ := exists_iteratedFDeriv_eq_smul_of_characteristicIdeal _ _
    (hIf η hη) (hIV η hη) hVtop
  have hvalue (x : Angles) (hx : x ∈ U)
      (hjet : iteratedFDeriv ℝ deg f x = c • iteratedFDeriv ℝ deg V x) :
      unitaryLieCartanCutoffTrace μ w cutoff x = c := by
    have h := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin deg => Angles) ℂ =>
      T (fun _ => x)) hjet
    have hfrad := iteratedFDeriv_radial_of_posHomogeneous deg hU hf hx
      (fun s hs => unitaryWeightedCutoffTrace_smul μ w hw hθ cutoff hx hs)
    simp only [_root_.smul_apply, hfrad, hVradial x hx] at h
    rw [smul_comm c] at h
    have hfc := (smul_right_injective ℂ hfact) h
    change V x * unitaryLieCartanCutoffTrace μ w cutoff x = c * V x at hfc
    exact mul_left_cancel₀ (hVnz x hx) (hfc.trans (mul_comm c (V x)))
  have hu : ∀ᶠ x in 𝓝 η, x ∈ U := hU.mem_nhds hη
  filter_upwards [hu, hfjet, hVjet] with x hx hfx hVx
  exact (hvalue x hx (hfx.trans (hc.trans (congrArg (c • ·) hVx.symm)))).trans
    (hvalue η hη hc).symm

end

end Langlands.RealReductive
