import Langlands.Global.HermitianKernelIdentity
import Langlands.Global.HermitianProductCutoff

/-! # Summable Hermitian phase coefficients of translated box tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura
open scoped TensorProduct ComplexConjugate

namespace Langlands.Global.WeilSiegel

open scoped ENNReal Pointwise
open Metric
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a

/-- An integrable frame test whose phase coefficients are absolutely summable. -/
def HasSummableFramePhases (f : Z → ℂ) : Prop :=
  Integrable f μ₀ ∧ Summable (framePhaseIntegral b σ a f)

omit [Module.Finite ℚ B] in
theorem HasSummableFramePhases.const_mul {f : Z → ℂ} (hf : HasSummableFramePhases b σ a f)
    (z : ℂ) : HasSummableFramePhases b σ a (fun x => z * f x) := by
  refine ⟨hf.1.const_mul z, (hf.2.mul_left z).congr fun t => ?_⟩
  simp only [framePhaseIntegral, mul_assoc, integral_const_mul]

theorem HasSummableFramePhases.sum {J : Type*} (s : Finset J) (f : J → Z → ℂ)
    (hf : ∀ j, HasSummableFramePhases b σ a (f j)) :
    HasSummableFramePhases b σ a (fun x => ∑ j ∈ s, f j x) := by
  refine ⟨integrable_finsetSum s (fun j _ => (hf j).1), ?_⟩
  have he (t) : framePhaseIntegral b σ a (fun x => ∑ j ∈ s, f j x) t =
      ∑ j ∈ s, framePhaseIntegral b σ a (f j) t := by
    simp only [framePhaseIntegral, Finset.sum_mul]
    apply integral_finsetSum
    intro j _
    apply (hf j).1.mul_bdd (c := 1) (continuous_subtype_val.comp
      (continuous_adelicFramePhase σ a t).inv).aestronglyMeasurable
    exact ae_of_all _ fun x => by simp
  refine (summable_sum (s := s) (f := fun j => framePhaseIntegral b σ a (f j))
    (fun j _ => (hf j).2)).congr fun t => ?_
  simpa only [Finset.sum_apply] using (he t).symm

private theorem overlap_shift (f : Z → ℂ) (x z : Z) :
    phaseOverlap μ₀ (shiftedFrameTest f x) z = phaseOverlap μ₀ f z := by
  unfold phaseOverlap shiftedFrameTest
  rw [← integral_add_left_eq_self (μ := μ₀) (fun u => ‖f u‖ * ‖f (u + z)‖) x]
  simp only [add_assoc]

private theorem overlap_fourier_shift (f : Z → ℂ) (x z : Z) :
    phaseOverlap μ₀ (F (shiftedFrameTest f x)) z = phaseOverlap μ₀ (F f) z := by
  simp [phaseOverlap, fourier_shiftedFrameTest]

private theorem common_overlap {f g : Z → ℂ} (hf : IsFrameBoxDominated f)
    (hi : Integrable f μ₀) (hg : IsFrameBoxDominated g) (hj : Integrable g μ₀) (m : ℕ) :
    ∃ U : AddSubgroup Bf, IsCompact (U : Set Bf) ∧ ∃ C : ℝ, 0 ≤ C ∧
      HasOverlapBound μ₀ (frameDisplacements U) m C f ∧
      HasOverlapBound μ₀ (frameDisplacements U) m C g := by
  obtain ⟨U, hU, C, hC, ho⟩ := exists_frame_overlap b f hf hi m
  obtain ⟨V, hV, D, _, ho'⟩ := exists_frame_overlap b g hg hj m
  refine ⟨U ⊔ V, ?_, max C D, le_max_of_le_left hC, ⟨?_, fun z => le_max_of_le_left (ho.2 z)⟩,
    ⟨?_, fun z => le_max_of_le_right (ho'.2 z)⟩⟩
  · have he : ((U ⊔ V : AddSubgroup Bf) : Set Bf) = (U : Set Bf) + (V : Set Bf) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hU.add hV
  · have h : U ≤ U ⊔ V := le_sup_left
    exact fun z hz => ho.1 z fun hx => hz ⟨h hx.1, h hx.2.1, h hx.2.2⟩
  · have h : V ≤ U ⊔ V := le_sup_right
    exact fun z hz => ho'.1 z fun hx => hz ⟨h hx.1, h hx.2.1, h hx.2.2⟩

private theorem continuous_section {W : Type} [TopologicalSpace W] (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) (x : W) : Continuous fun y => (p x y : ℂ) :=
  continuous_subtype_val.comp (hp.comp (continuous_const.prodMk continuous_id))

variable [IsSimpleRing B]

private theorem shifted_inversion (ha : IsUnit (a : B)) (f : Z → ℂ)
    (hf : IsFrameRowTest b f) (hF : IsFrameRowTest b (F f)) (x z : Z) :
    (∫ y, F (shiftedFrameTest f x) y * conj (P z y : ℂ) ∂μ₀) = shiftedFrameTest f x z := by
  rw [shiftedFrameTest, ← frameFourier_inversion b σ a ha f hf hF (x + z)]
  simp only [fourier_shiftedFrameTest, adelicFramePairing_add_left, Circle.coe_mul, map_mul,
    mul_assoc]

/-- No common finite box is required for the translates. -/
theorem IsFrameFourierBox.summable_shift (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {L : Submodule ℤ B} [Submodule.IsLattice ℚ L]
    (ht : IsFrameFourierBox b σ a L) (φ : SchwartzMap X ℂ) (x : Z) :
    HasSummableFramePhases b σ a (shiftedFrameTest (frameBoxTest L φ) x) := by
  let f := frameBoxTest L φ
  obtain ⟨hc, hc', hf'⟩ := ht φ
  have hf : IsFrameBoxDominated f := ⟨hc.measurable, L, inferInstance, φ, fun _ => le_rfl⟩
  have h := isFrameRowTest_of_box b f hc hf
  have h' := isFrameRowTest_of_box b _ hc' hf'
  obtain ⟨U, hU, C, hC, ho, ho'⟩ := common_overlap b hf h.2.1 hf' h'.2.1 (finrank ℝ X + 1)
  let g := shiftedFrameTest f x
  have hg : Continuous g := hc.comp (continuous_const.add continuous_id')
  have hgi : Integrable g μ₀ := (measurePreserving_add_left μ₀ x).integrable_comp_of_integrable h.2.1
  have hFg : Continuous (F g) := by
    have he : F g = fun y => F f y * conj (P x y : ℂ) := funext (fourier_shiftedFrameTest b σ a f x)
    rw [he]
    exact hc'.mul (Complex.continuous_conj.comp (continuous_section P (continuous_adelicFramePairing σ a) x))
  have hFgi : Integrable (F g) μ₀ := by
    apply h'.2.1.norm.mono' hFg.aestronglyMeasurable
    exact ae_of_all _ fun y => by simp [g, f, fourier_shiftedFrameTest]
  refine ⟨hgi, summable_framePhaseIntegral b σ a U hσ hdiv hU hC g hg.measurable hgi
    hFg.measurable hFgi (shifted_inversion b σ a ha f h h' x) ?_ ?_⟩
  · simpa only [HasOverlapBound, g, overlap_shift] using ho
  · simpa only [HasOverlapBound, g, overlap_fourier_shift] using ho'

open Set

set_option maxHeartbeats 1300000 in
/-- A compactly supported test is dominated by a single product test with
summable phase coefficients and a Fourier-positive real factor. -/
theorem IsFrameFourierBox.exists_product_majorant (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {L : Submodule ℤ B} [Submodule.IsLattice ℚ L]
    (ht : IsFrameFourierBox b σ a L) (dx : Measure A) [dx.IsAddHaarMeasure]
    (f : Z → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ p : A → ℝ, Continuous p ∧ HasCompactSupport p ∧ (∀ x, 0 ≤ p x) ∧
      HasNonnegativeFourier dx p ∧ ∃ φ : Xf → ℂ, HasSummableFramePhases b σ a (frameProductTest p φ) ∧
        ∀ z, ‖f z‖ ≤ (frameProductTest p φ z).re := by
  have hK := hs.isCompact.image continuous_fst
  obtain ⟨p, hp, hps, hn, hpos, hFour⟩ := exists_fourier_positive_bump dx
    ((hK.image continuous_fst).union
      ((hK.image continuous_snd.fst).union (hK.image continuous_snd.snd)))
  let g : X → ℂ := fun x => ((p x.1 * (p x.2.1 * p x.2.2) : ℝ) : ℂ)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp
    ((hp.comp contDiff_fst).mul ((hp.comp contDiff_snd.fst).mul (hp.comp contDiff_snd.snd)))
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hps.isCompact.prod (hps.isCompact.prod hps.isCompact))
    intro x hx
    exact ⟨subset_tsupport _ (fun h => hx (by simp [g, h])),
      subset_tsupport _ (fun h => hx (by simp [g, h])),
      subset_tsupport _ (fun h => hx (by simp [g, h]))⟩
  let ψ := hgs.toSchwartzMap hg
  let I := Xf × ℕ
  let v : I → Xf → ℂ := fun i y =>
    (i.2 : ℂ) * (frameBox L).indicator (fun _ => (1 : ℂ)) (-i.1 + y)
  let G := fun i : I => frameProductTest p (v i)
  have he (i : I) : G i = fun z =>
      (i.2 : ℂ) * shiftedFrameTest (frameBoxTest L ψ) (0, -i.1) z := by
    funext z
    change g z.1 * v i z.2 = (i.2 : ℂ) * shiftedFrameTest (frameBoxTest L g) (0, -i.1) z
    by_cases h : -i.1 + z.2 ∈ frameBox L <;>
      simp [v, shiftedFrameTest, frameBoxTest, h, mul_comm]
  have hcont (i : I) : Continuous (G i) := by
    rw [he i]
    exact continuous_const.mul ((ht ψ).1.comp (continuous_const.add continuous_id'))
  have hnn (i : I) (z : Z) : 0 ≤ (G i z).re := by
    by_cases h : -i.1 + z.2 ∈ frameBox L
    · simp [G, frameProductTest, v, h, Complex.mul_re]
      exact mul_nonneg (mul_nonneg (hn _) (mul_nonneg (hn _) (hn _))) (Nat.cast_nonneg _)
    · simp [G, frameProductTest, v, h]
  let U := fun i : I => {z | ‖f z‖ < (G i z).re}
  have hU (i) : IsOpen (U i) := isOpen_lt hc.norm (Complex.continuous_re.comp (hcont i))
  have hcover : tsupport f ⊆ ⋃ i, U i := by
    intro z hz
    have hmem : z.1 ∈ Prod.fst '' tsupport f := mem_image_of_mem _ hz
    have hpos' : 0 < p z.1.1 * (p z.1.2.1 * p z.1.2.2) :=
      mul_pos (hpos _ (Or.inl (mem_image_of_mem _ hmem)))
        (mul_pos (hpos _ (Or.inr (Or.inl (mem_image_of_mem _ hmem))))
          (hpos _ (Or.inr (Or.inr (mem_image_of_mem _ hmem)))))
    obtain ⟨n, hn'⟩ := exists_nat_gt (‖f z‖ / (p z.1.1 * (p z.1.2.1 * p z.1.2.2)))
    refine mem_iUnion.mpr ⟨(z.2, n), ?_⟩
    have h0 := (RationalLattice.completedIntegralLattice L).zero_mem
    have hz0 : (0 : Xf) ∈ frameBox L := ⟨h0,h0,h0⟩
    simpa [U, G, frameProductTest, v, hz0, Complex.mul_re, mul_comm] using
      (div_lt_iff₀ hpos').mp hn'
  obtain ⟨s, hs'⟩ := hs.isCompact.elim_finite_subcover U hU hcover
  refine ⟨p, hp.continuous, hps, hn, hFour, fun y => ∑ i ∈ s, v i y, ?_⟩
  rw [show frameProductTest p (fun y => ∑ i ∈ s, v i y) = (fun z => ∑ i ∈ s, G i z) by
    funext z; simp only [G, frameProductTest, Finset.mul_sum]]
  constructor
  · apply HasSummableFramePhases.sum
    intro i
    rw [he]
    exact (ht.summable_shift b σ a ha hσ hdiv ψ _).const_mul b σ a _
  · intro z
    rw [Complex.re_sum]
    by_cases hz : z ∈ tsupport f
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hs' hz)
      exact le_trans (le_of_lt hzi) (Finset.single_le_sum (f := fun i => (G i z).re)
        (fun i _ => hnn i z) hi)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact Finset.sum_nonneg fun i _ => hnn i z

end Langlands.Global.WeilSiegel
