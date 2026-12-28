import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexSL2

/-! # Complex compact product tests for the pinned Weyl matrix -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.LocalFactor.Archimedean.RealSwapGamma
  Langlands.Archimedean.ComplexUnitary Wall Wall.ComplexKernel
  ArchimedeanFactors _root_.MeasureTheory Filter
open scoped _root_.Topology ComplexConjugate NNReal
open private initial from Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRegular
open private ComplexKernel.initial_point from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine
open private PlanarChart.exponent from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexChart

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ} {x y : P.ComplexDual}
  {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P} {d : ComplexCharacterData}

private def compactArg (k s : R.maximalCompact) (t : SU) : R.maximalCompact :=
  k * ⟨ι (inclusion t⁻¹), p.compact _ (inclusion_unitary _)⟩ * s

/-- Restriction to the compact root orbit with a right translation by `s`. -/
def complexOrbit (x : P.ComplexDual) (ℓ : σ.Space →L[ℂ] ℂ) (k s : R.maximalCompact) :
    P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ) where
  toFun U := ⟨fun t => ℓ (U.val (p.compactArg k s t)),
    ℓ.continuous.comp ((ParabolicPair.continuous_of_mem_normalizedInductionSmooth U.property).comp
      ((continuous_const.mul (ι.continuous.comp (inclusion.continuous.comp continuous_inv))).mul
        continuous_const))⟩
  map_add' _ _ := ContinuousMap.ext fun _ => map_add ℓ _ _
  map_smul' c _ := ContinuousMap.ext fun _ => map_smul ℓ c _

private theorem values_separate (hP : P.IsMinimal) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (s : R.maximalCompact) (U V : P.normalizedInductionSmooth σ x)
    (h : ∀ k, p.complexOrbit x ℓ k s U 1 = p.complexOrbit x ℓ k s V 1) : U = V := by
  apply ext_compact_coefficient hP hi hℓ
  intro k
  have he : p.compactArg (k * s⁻¹) s 1 = k := by
    apply Subtype.ext
    change (↑(k * s⁻¹) : G) * ι (inclusion 1⁻¹) * s.val = k.val
    rw [inv_one, map_one, map_one, mul_one, Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right]
  have e := h (k * s⁻¹)
  change ℓ (U.val (p.compactArg _ _ 1)) = ℓ (V.val (p.compactArg _ _ 1)) at e
  rwa [he] at e

private theorem circle_sign (b : SplitCompact ι σ ℓ d.character) (t : ℝ) :
    ∃ m : P.zeroLeviSubgroup, ι (inclusion (circle t)) = m ∧
      ∀ v, ℓ (σ.action m v) = Complex.exp (d.weight * (t * Complex.I)) * ℓ v := by
  let z : ℂˣ := Units.mk0 (Complex.exp (t * Complex.I)) (Complex.exp_ne_zero _)
  have hz : ‖z.val‖ = 1 := by simp [z, Complex.norm_exp]
  have he : inclusion (circle t) = sl2Diag z := by
    apply Subtype.ext
    change (circle t).val = _
    rw [circle_val]
    simp [sl2Diag, Units.val_inv_eq_inv_val, z, Complex.exp_neg]
  refine ⟨⟨_, b.mem z hz⟩, congrArg ι he, fun v => ?_⟩
  rw [b.eigen z hz, d.character_eq, hz, Complex.ofReal_one, div_one, Complex.one_cpow,
    mul_one, Complex.exp_int_mul]
  rfl

private theorem values_weight (k s : R.maximalCompact) (U : P.normalizedInductionSmooth σ x)
    (h : ∀ t : ℝ, ∃ m : P.zeroLeviSubgroup, ι (inclusion (circle t)) * s.val = s.val * m.val ∧
      ∀ v, ℓ (σ.action m v) = Complex.exp (d.weight * (t * Complex.I)) * ℓ v) :
    Weight d.weight (p.complexOrbit x ℓ k s U) := by
  intro t a
  obtain ⟨m, hm, he⟩ := h t
  have h' : (ι (inclusion (circle t)))⁻¹ * s.val = s.val * m.val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hm, mul_assoc, mul_inv_cancel, mul_one]
  have hf : (p.compactArg k s (circle t * a)).val = (p.compactArg k s a).val * (m⁻¹).val := by
    change k.val * ι (inclusion (circle t * a)⁻¹) * s.val = k.val * ι (inclusion a⁻¹) * s.val * (m⁻¹).val
    rw [mul_inv_rev, map_mul, map_mul, map_inv inclusion (circle t), map_inv ι, ← mul_assoc,
      mul_assoc _ _ s.val, h', ← mul_assoc, Subgroup.coe_inv]
  change ℓ (U.val (p.compactArg k s (circle t * a))) = _ * ℓ (U.val (p.compactArg k s a))
  rw [hf, ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth U.property _ _ (m⁻¹).property,
    inv_inv, he]

private theorem chart_step (k s : R.maximalCompact) (t : SU) (z : ℂ) :
    (p.compactArg k s ((chart z)⁻¹ * t)).val =
      (p.compactArg k 1 t).val * ι (inclusion (chart z)) * s.val := by
  change k.val * ι (inclusion ((chart z)⁻¹ * t)⁻¹) * s.val =
    k.val * ι (inclusion t⁻¹) * (↑(1 : R.maximalCompact) : G) * ι (inclusion (chart z)) * s.val
  rw [mul_inv_rev, inv_inv, map_mul, map_mul, Subgroup.coe_one, mul_one, ← mul_assoc]

private theorem area_convolution {z : ℂ} (hz : 0 < z.re) (f : C(SU, ℂ)) (t : SU) :
    convolution z f t = ∫ a, swapRadial z a * f ((chart a)⁻¹ * t) ∂complexStandardMeasure.measure := by
  rw [convolution_apply hz]
  change _ = ∫ a, swapRadial z a * f ((chart a)⁻¹ * t) ∂((2 : ℝ≥0) • volume)
  rw [integral_smul_nnreal_measure]
  change _ = ((2 : ℝ≥0) : ℝ) • (∫ a, swapRadial z a * f ((chart a)⁻¹ * t))
  norm_num [Complex.real_smul]

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  (A : w.Continuation σ (p.quotientMeasure complexStandardMeasure w))
  (B : w.inverseLift.Continuation (w.act σ) (p.quotientMeasure complexStandardMeasure w.inverseLift))
  {l : ℂ → P.ComplexDual}

omit [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain] in
set_option maxHeartbeats 1200000 in
private theorem complex_forward (hw : ι sl2Weyl = w.rep) (b : SplitCompact ι σ ℓ d.character)
    (hl : ∀ z, l z p.H / 2 = z) (k : R.maximalCompact) :
    Orbit x y (fun z => A.value (l z)) (p.complexOrbit x ℓ k 1) (p.complexOrbit y ℓ k (p.compactShift hw))
      d.weight id := by
  refine ⟨fun U _ => p.values_weight k 1 U ?_, fun U _ => ?_⟩
  · intro t
    obtain ⟨m, hm, he⟩ := circle_sign b t
    exact ⟨m, by rw [hm, Subgroup.coe_one, one_mul, mul_one], he⟩
  obtain ⟨a, ha⟩ := ComplexKernel.initial_point continuous_id Function.surjective_id
  refine ⟨a, ha.frequently.mono fun z hz => ⟨hz.1, hz.2, ?_⟩⟩
  apply ContinuousMap.ext
  intro t
  let j := p.compactArg k (p.compactShift hw) t
  have hi := initial p complexStandardMeasure hw (u := l z) (by
    have e := congrArg Complex.re (hl z)
    rw [Complex.div_ofNat_re] at e
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp (e.symm ▸ hz.1))
  have hm : MeasurePreserving Complex.conjLIE complexStandardMeasure.measure
      complexStandardMeasure.measure := by
    refine ⟨Complex.conjLIE.continuous.measurable, ?_⟩
    change Measure.map _ ((2 : ℝ≥0) • volume) = (2 : ℝ≥0) • volume
    rw [Measure.map_smul, Complex.conjLIE.measurePreserving.map_eq]
    exact Complex.conjLIE.continuous.aemeasurable
  have e := p.orbit_integral complexStandardMeasure A hi U j ℓ _ ((Measure.measurePreserving_neg _).comp hm)
  change ℓ ((inPicture x y (A.value (l z)) U).val j) = _
  rw [inPicture_apply, flatTransport_compact, e, area_convolution hz.1]
  apply integral_congr_ae
  filter_upwards with a
  have hρ : P.rho p.H = 2 := by rw [p.rho complexStandardMeasure, Complex.finrank_real_complex, Nat.cast_ofNat]
  have hf := p.forward_factor hw (lower_inverse a) (p.compactArg k 1 t).val
  have hj : j.val = (p.compactArg k 1 t).val * w.rep⁻¹ := by
    simp only [j, compactArg, compactShift, Subgroup.coe_mul, Subgroup.coe_inv, mul_one]
  rw [← hj, ← mul_one ((p.compactArg k 1 t).val * ι (inclusion (chart a))),
    ← Subgroup.coe_one (H := R.maximalCompact), ← p.chart_step] at hf
  change ℓ (w.kernel (flatTransport σ x (l z) U) j (p.quotient w (-conj a))) = _
  rw [p.orbit_kernel U _ _ _ _ _ _ hf (PlanarChart.exponent (l z) a hρ), hl, map_smul, smul_eq_mul]
  rfl

set_option maxHeartbeats 1200000 in
private theorem complex_reverse (hw : ι sl2Weyl = w.rep) (b : SplitCompact ι σ ℓ d.character)
    (hl : ∀ z, l z p.H / 2 = z) (k : R.maximalCompact) :
    Orbit y x (fun z => w.returning (B.value (w.parameter (l z))))
      (p.complexOrbit y ℓ k (p.compactShift hw)) (p.complexOrbit x ℓ k 1) d.weight (-id) := by
  refine ⟨fun U _ => p.values_weight k (p.compactShift hw) U ?_, fun U _ => ?_⟩
  · intro t
    obtain ⟨m, hm, he⟩ := circle_sign b t
    refine ⟨w.levi.symm m, ?_, fun v => ?_⟩
    · change ι (inclusion (circle t)) * w.rep⁻¹ = w.rep⁻¹ * (w.levi.symm m).val
      rw [hm, mul_inv_eq_iff_eq_mul, ← w.conjM, w.levi.apply_symm_apply]
    · change ℓ (σ.action (w.levi (w.levi.symm m)) v) = _
      rw [w.levi.apply_symm_apply, he]
  obtain ⟨a, ha⟩ := ComplexKernel.initial_point (g := -id) continuous_id.neg (fun z => ⟨-z, neg_neg z⟩)
  refine ⟨a, ha.frequently.mono fun z hz => ⟨hz.1, hz.2, ?_⟩⟩
  apply ContinuousMap.ext
  intro t
  let j := p.compactArg k 1 t
  have hp : w.parameter (l z) p.H / 2 = (-id : ℂ → ℂ) z := by
    change l z (w.split p.H) / 2 = -z
    rw [p.split_H hw, map_neg, neg_div, hl]
  have hi := p.initial_reverse complexStandardMeasure hw (ν := w.parameter (l z)) (by
    have e := congrArg Complex.re hp
    rw [Complex.div_ofNat_re] at e
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp (e.symm ▸ hz.1))
  have e := p.orbit_integral complexStandardMeasure B hi U j ℓ Neg.neg (Measure.measurePreserving_neg _)
  change ℓ ((inPicture y x (w.returning (B.value (w.parameter (l z)))) U).val j) = _
  rw [inPicture_apply, flatTransport_compact, w.returning_apply, e, area_convolution hz.1]
  apply integral_congr_ae
  filter_upwards with a
  have hρ : P.rho p.H = 2 := by rw [p.rho complexStandardMeasure, Complex.finrank_real_complex, Nat.cast_ofNat]
  have hf := p.reverse_factor hw (upper_inverse a) j.val
  have hj : (p.compactArg k (p.compactShift hw) ((chart a)⁻¹ * t)).val =
      j.val * ι (inclusion (chart a)) * w.rep⁻¹ := p.chart_step _ _ _ _
  rw [← hj] at hf
  rw [p.orbit_kernel U _ _ _ _ _ _ hf (PlanarChart.exponent (w.parameter (l z)) a hρ), hp,
    map_smul, smul_eq_mul]
  rfl

set_option maxHeartbeats 1600000 in
/-- Both unnormalized products for the complex split wall with twice planar measure. -/
theorem complex_lineTests (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (line : WeylLift.CommonLine A B (p.wallVector 2) l) :
    WeylLift.LineTests A B (angularSpectrum 1 d hd) (p.wallVector 2) l := by
  have hl (z : ℂ) : l z p.H / 2 = z := by
    have e := line.eval z
    rw [wallVector, map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      mul_comm, ← div_eq_mul_inv] at e
    exact e
  let X := fun k => p.complexOrbit (σ := σ) (l 0) ℓ k 1
  let Y := fun k => p.complexOrbit (σ := w.act σ) (w.parameter (l 0)) ℓ k (p.compactShift hw)
  have hX := p.values_separate (x := l 0) hP hi hℓ 1
  have hY := p.values_separate (σ := w.act σ) (x := w.parameter (l 0)) hP (w.act_isIrreducible hi)
    hℓ (p.compactShift hw)
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  have hb := WeylLift.admissible_act (w := w) (hw ▸ p.compact_weyl) ha
  have hA := A.curveRegularity hu line.forward
  have hB := w.curveRegularity_returning B hu line.backward
  have he (z : ℂ) : (angularSpectrum 1 d hd).density z = inducedPair d.weight.natAbs z := by
    simpa using angularSpectrum_density 1 d hd z
  have h₁ := p.complex_forward (x := l 0) (y := w.parameter (l 0)) A hw b hl
  have h₂ := p.complex_reverse (x := l 0) (y := w.parameter (l 0)) B hw b hl
  refine ⟨line, ⟨l 0, productTests X Y hX h₁ h₂ ha hb hA hB differentiable_id
    ⟨Complex.I, by simp⟩ he⟩, w.parameter (l 0), productTests Y X hY h₂ ?_ hb ha hB hA
      (differentiable_id.neg) ⟨Complex.I, by simp⟩ ?_⟩
  · rw [neg_neg]
    exact h₁
  · intro z
    rw [he, Pi.neg_apply, id_eq, inducedPair, inducedPair, neg_neg, mul_comm]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
