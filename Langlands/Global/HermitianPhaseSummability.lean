import Langlands.Global.HermitianPhaseDecay
import Langlands.Global.HermitianFrameIsometry
import Langlands.Global.HermitianLevelDensity

/-! # Summability for box-dominated Hermitian tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura
open scoped TensorProduct ComplexConjugate

namespace Langlands.Global.WeilSiegel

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

/-- Translation with the sign giving the inverse Fourier kernel. -/
def shiftedFrameTest (f : Z → ℂ) (x z : Z) := f (x + z)

theorem fourier_shiftedFrameTest (f : Z → ℂ) (x y : Z) :
    F (shiftedFrameTest f x) y = F f y * conj (P x y : ℂ) := by
  unfold phaseFourier
  rw [← integral_add_left_eq_self (μ := μ₀) (fun z => f z * (P z y : ℂ)) x,
    ← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [shiftedFrameTest, adelicFramePairing_add_left, Circle.coe_mul]
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]

variable [IsSimpleRing B]

private theorem continuous_pairing_section {W : Type} [TopologicalSpace W] (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) (x : W) : Continuous fun y => (p x y : ℂ) :=
  continuous_subtype_val.comp (hp.comp (continuous_const.prodMk continuous_id))

theorem frameFourier_inversion (ha : IsUnit (a : B)) (f : Z → ℂ) (hf : IsFrameRowTest b f)
    (hF : IsFrameRowTest b (F f)) (x : Z) :
    (∫ y, F f y * conj (P x y : ℂ) ∂μ₀) = f x := by
  have h := hasPhasePoisson_frame b σ a ha f hf hF.2.2
  simp_rw [← fourier_shiftedFrameTest b σ a f x]
  have he : shiftedFrameTest f x 0 = f x := by simp [shiftedFrameTest]
  refine Eq.trans ?_ he
  refine integral_phaseFourier_eq_zero_eval μ₀ P (frameLattice B)
    (adelicFramePairing_add_right σ a) (adelicFramePairing_add_left σ a)
    (adelicFramePairing_lattice σ a) (adelicFramePairing_separating σ a ha)
    (isAddFundamentalDomain_frameDomain b) (frameHaar_frameDomain b) ?_
    _ ?_ (summable_frameLattice_add b f hf.2.2 x) ?_
  · intro γ
    exact (continuous_pairing_section P (continuous_adelicFramePairing σ a) γ).measurable
  · have hc := continuous_pairing_section P (continuous_adelicFramePairing σ a) x
    have he' : F (shiftedFrameTest f x) = fun y => F f y * conj (P x y : ℂ) :=
      funext (fourier_shiftedFrameTest b σ a f x)
    rw [he']
    apply hF.2.1.norm.mono' (hF.1.mul (Complex.continuous_conj.comp hc)).aestronglyMeasurable
    exact ae_of_all _ fun y => by simp
  · intro y
    let g := phaseModulation P (shiftedFrameTest f x) y
    have hg : (fun z => phaseModulation P f y (z - -x)) = fun z => g z * (P x y : ℂ) := by
      funext z
      simp only [g, phaseModulation, shiftedFrameTest, sub_neg_eq_add, add_comm z x,
        adelicFramePairing_add_left, Circle.coe_mul]
      ring
    have hp := h (-x) y
    dsimp only at hp
    rw [hg] at hp
    have hpt (z : Z) : phaseModulation P f y (z - -x) = g z * (P x y : ℂ) := congrFun hg z
    simp_rw [hpt] at hp
    have he' : F (fun z => g z * (P x y : ℂ)) = fun z => F g z * (P x y : ℂ) := by
      funext z
      unfold phaseFourier
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    rw [he', tsum_mul_right, tsum_mul_right] at hp
    exact mul_right_cancel₀ (Circle.coe_ne_zero _) hp

open RationalLattice
open scoped Pointwise

omit [IsSimpleRing B] in
theorem exists_frame_overlap (f : Z → ℂ) (hf : IsFrameBoxDominated f) (hi : Integrable f μ₀)
    (m : ℕ) : ∃ U : AddSubgroup Bf, IsCompact (U : Set Bf) ∧
      ∃ C : ℝ, 0 ≤ C ∧ HasOverlapBound μ₀ (frameDisplacements U) m C f := by
  obtain ⟨_, L, hL, φ, hφ⟩ := hf
  let U := completedIntegralLattice L
  obtain ⟨M, hM, hm⟩ := φ.decay m 0
  obtain ⟨N, hN, hn⟩ := φ.decay 0 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at hm hn
  refine ⟨U, (isCompact_isOpen_completedIntegralLattice L).1,
    2 * (∫ x, ‖f x‖ ∂μ₀) * (2 ^ m * max N M), ?_, ?_⟩
  · have hnn : 0 ≤ ∫ x, ‖f x‖ ∂μ₀ := integral_nonneg (fun x => norm_nonneg (f x))
    positivity
  · apply hasOverlapBound_of_decay μ₀ _ f hi m (0 : X)
    · intro x hx
      have h := hφ x
      rw [frameBoxTest, Set.indicator_of_notMem (show x ∉ Prod.snd ⁻¹' frameBox L from hx),
        norm_zero] at h
      exact norm_le_zero_iff.mp h
    · intro x
      have h : ‖f x‖ ≤ ‖φ x.1‖ := by
        refine (hφ x).trans ?_
        rw [frameBoxTest]
        by_cases hx : x ∈ Prod.snd ⁻¹' frameBox L <;> simp [hx]
      rw [sub_zero]
      refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
      rcases le_total 1 ‖x.1‖ with hx | hx
      · rw [max_eq_right hx, mul_comm]
        exact le_max_of_le_right (hm _)
      · rw [max_eq_left hx, one_pow, mul_one]
        exact le_max_of_le_left (hn _)

omit [IsSimpleRing B] in
private theorem overlap_mono {U V : AddSubgroup Bf} {C D : ℝ} {m : ℕ} {f : Z → ℂ}
    (h : HasOverlapBound μ₀ (frameDisplacements U) m C f) (hu : U ≤ V) (hc : C ≤ D) :
    HasOverlapBound μ₀ (frameDisplacements V) m D f := by
  exact ⟨fun z hz => h.1 z fun hx => hz ⟨hu hx.1, hu hx.2.1, hu hx.2.2⟩,
    fun z => (h.2 z).trans hc⟩

/-- The box assumptions on the test and its transform suffice for summability
when all nonzero elements of the algebra are units. -/
theorem summable_framePhaseIntegral_of_box (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (f : Z → ℂ)
    (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f)) :
    Summable (framePhaseIntegral b σ a f) := by
  have h := isFrameRowTest_of_box b f hc hf
  have h' := isFrameRowTest_of_box b _ hc' hf'
  obtain ⟨U, hU, C, hC, ho⟩ := exists_frame_overlap b f hf h.2.1 (finrank ℝ X + 1)
  obtain ⟨V, hV, D, _, ho'⟩ := exists_frame_overlap b _ hf' h'.2.1 (finrank ℝ X + 1)
  have huv : IsCompact ((U ⊔ V : AddSubgroup Bf) : Set Bf) := by
    have he : ((U ⊔ V : AddSubgroup Bf) : Set Bf) = (U : Set Bf) + (V : Set Bf) := by
      ext x
      exact AddSubgroup.mem_sup
    rw [he]
    exact hU.add hV
  exact summable_framePhaseIntegral b σ a _ hσ hdiv huv (le_max_of_le_left hC) f hf.1 h.2.1
    hf'.1 h'.2.1 (frameFourier_inversion b σ a ha f h h')
    (overlap_mono b ho le_sup_left (le_max_left C D)) (overlap_mono b ho' le_sup_right (le_max_right C D))

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

/-- For a division algebra the box hypotheses give a continuous density
whose value at the identity is the full phase series. -/
theorem exists_frameLevelDensity_of_box {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (f : Z → ℂ) (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f)) :
    ∃ D, IsFrameLevelDensity σ a c b f D ∧
      D (matrixQuotientMap 0) = phaseIntegralSeries μ₀ (adelicFramePhase σ a) f := by
  have hi := (isFrameRowTest_of_box b f hc hf).2.1
  have hs := summable_framePhaseIntegral_of_box b σ a ha hσ hdiv f hc hf hc' hf'
  have hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B) := fun t ht =>
    hdiv _ (fun h => ht (Subtype.ext h))
  exact ⟨frameLevelDensity σ a c b f hi, isFrameLevelDensity_of_summable σ a c b hu f hi hs,
    frameLevelDensity_origin σ a c b hu f hi hs⟩

end Langlands.Global.WeilSiegel
