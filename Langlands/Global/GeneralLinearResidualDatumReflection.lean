import Langlands.Global.GeneralLinearResidualPairedHeight
import Langlands.Global.GeneralLinearResidualDatumEqualRanks

/-! # Reflection symmetry of packet evaluation exponents -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {d : Fin b → ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

private theorem integral_paired_le (u : DatumCentreSpace d) (τ : W)
    {K : DatumCentreSpace d → ℂ} (hK : Integrable K Measure.addHaar)
    (I : Finset Y) (c : Y → ℂ) {B : ℝ}
    (h : ∀ z : Z, (∀ i, |(z i).re| ≤ ‖u.val‖) → ∀ e : W,
      ‖heightTranslateSum I c z‖ * ‖heightTranslateSum I c (reflectedHeight z ∘ e)‖ ≤ B) :
    ‖∑ y ∈ I, ∑ t ∈ I, conj (c y) * (c t * conj (∫ x, K x *
      weylHeightTest τ y t (datumCentrePoint d u x) ∂Measure.addHaar))‖ ≤
      (∫ x, ‖K x‖ ∂Measure.addHaar) * B := by
  let f (y t : Y) (x : DatumCentreSpace d) := c y * (conj (c t) *
    (K x * weylHeightTest τ y t (datumCentrePoint d u x)))
  have hf (y t : Y) : Integrable (f y t) Measure.addHaar := by
    have hc : Continuous (fun x => weylHeightTest τ y t (datumCentrePoint d u x)) := by
      apply (weylHeightTest_differentiable τ y t).continuous.comp
      exact continuous_pi fun j => continuous_const.add
        ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtype_val)).mul
          continuous_const)
    have hi := hK.mul_bdd (c := ‖weylHeightTest τ y t (datumCentrePoint d u 0)‖)
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x =>
        (norm_weylHeightTest_eq τ y t (fun i => by simp [datumCentrePoint])).le)
    exact (hi.const_mul _).const_mul _
  have he : (∑ y ∈ I, ∑ t ∈ I, conj (c y) * (c t * conj (∫ x, K x *
      weylHeightTest τ y t (datumCentrePoint d u x) ∂Measure.addHaar))) =
      conj (∫ x, ∑ y ∈ I, ∑ t ∈ I, f y t x ∂Measure.addHaar) := by
    rw [integral_finsetSum I (fun y _ => integrable_finsetSum I fun t _ => hf y t), map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum I (fun t _ => hf y t)]
    simp only [f, integral_const_mul, map_sum, map_mul, starRingEnd_self_apply]
  rw [he, Complex.norm_conj, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (hK.norm.mul_const B)
  refine Filter.Eventually.of_forall fun x => ?_
  let z := datumCentrePoint d u x
  have hz (i : Fin b) : |(z i).re| ≤ ‖u.val‖ := by
    simpa [z, datumCentrePoint, Real.norm_eq_abs] using norm_le_pi_norm u.val i
  have he' : conj (∑ y ∈ I, ∑ t ∈ I, f y t x) = conj (K x) *
      (conj (heightTranslateSum I c z) * heightTranslateSum I c (reflectedHeight z ∘ τ)) := by
    simp only [f, heightTranslateSum, z, map_sum, map_mul, starRingEnd_self_apply,
      weylHeightTest_conj, Finset.sum_mul, Finset.mul_sum, reflectedHeight, Function.comp_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => by ring
  rw [← Complex.norm_conj (∑ y ∈ I, ∑ t ∈ I, f y t x), he', norm_mul, norm_mul,
    Complex.norm_conj, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (h z hz τ) (norm_nonneg _)

variable {F : Type} [Field F] [NumberField F] {a : ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {φ : AdelicGL F (a + 1) → ℂ} {f : (Fin b → ℝ) → ℂ} {s : Fin b → ℂ}

/-- Sum of the masses of the absolute values of the compactly averaged
Weyl kernels on the plane of real centre `u`. -/
def DatumGramContour.averagedKernelMass (C : DatumGramContour F a d hd)
    (φ : AdelicGL F (a + 1) → ℂ) (f : Y → ℂ) (u : DatumCentreSpace d) : ℝ :=
  ∑ i, ∫ x, ‖C.averagedKernel φ f u i x‖ ∂Measure.addHaar

theorem DatumGramContour.pairedHeightBound {C : DatumGramContour F a d hd}
    {hc : C.HasCorootChart} {u : DatumCentreSpace d} (hi : C.IntegrableInitialKernel φ f u)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : (Fin b → ℝ) → E} {k : ℂ}
    (he : ∀ y t, ⟪v y, v t⟫_ℂ = k * C.averagedPairing hc φ f u y t)
    (w : E) (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s) :
    HasPairedHeightBound s ‖u.val‖ := by
  let A := C.averagedKernelMass φ f u
  have ha : 0 ≤ A := by unfold A averagedKernelMass; positivity
  refine ⟨‖w‖ ^ 2 * (‖k‖ * A) + 1, by positivity, fun g hg B hB h => ?_⟩
  change g ∈ Submodule.span ℂ (Set.range (@heightShiftCharacter b)) at hg
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  let I := c.support
  let V := ∑ y ∈ I, c y • v y
  have hv : (∑ y ∈ I, c y * heightShiftCharacter y s) = ⟪w, V⟫_ℂ := by
    simp only [V, inner_sum, inner_smul_right, hp]
  have hv' : ⟪V, V⟫_ℂ = k * ∑ i, ∑ y ∈ I, ∑ t ∈ I, conj (c y) * (c t * conj (∫ x,
      C.averagedKernel φ f u i x * weylHeightTest (C.weylOrder hc i) y t (datumCentrePoint d u x)
        ∂Measure.addHaar)) := by
    unfold V
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, he, averagedPairing, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
  have hbound : ‖V‖ ^ 2 ≤ ‖k‖ * (A * B) := by
    rw [show ‖V‖ ^ 2 = ‖⟪V, V⟫_ℂ‖ by simp [inner_self_eq_norm_sq_to_K], hv', norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold A averagedKernelMass
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      integral_paired_le u (C.weylOrder hc i) (C.integrable_averagedKernel hi i) I c h)
  rw [hv]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow, add_mul, one_mul, mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)).trans (le_add_of_nonneg_right hB)

theorem HasDatumPacketEvaluation.reflection [CompactSpace (AdeleQuotient F)]
    {S : ∀ i, CuspidalOperatorRealization F (d i)} (H : HasDatumPacketEvaluation d hd S φ s) :
    HasHeightReflection s := by
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨R, hR⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨u, hu⟩ := C.exists_regularAt R
  obtain ⟨hr, hi⟩ := hR u hu
  have hgram := he u hr hf hs
  rw [C.initialPairing_eq_averagedPairing hc (hi hf hs)] at hgram
  exact (DatumGramContour.pairedHeightBound (hi hf hs) hgram w hp).reflection

end Langlands.Global.GeneralLinearResidual
