import Langlands.Global.HermitianBoxDual
import Langlands.Global.RankinSelberg.SchwartzBruhatProof.ArchFourier

/-! # Fourier transforms of Hermitian lattice box tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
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

/-- The positive-sign transform for the real polar trace pairing. -/
def realFrameFourier (dx : Measure X) (φ : X → ℂ) : X → ℂ :=
  pairingFourier dx (framePolarMap (σ.baseChange ℝ) (realLevel σ a)) φ

variable (L : Submodule ℤ B) [Submodule.IsLattice ℚ L]

theorem continuous_frameBoxTest (φ : SchwartzMap X ℂ) : Continuous (frameBoxTest L φ) := by
  have h : IsClopen (frameBox L) :=
    ⟨(frameBox_compact_open L).1.isClosed, (frameBox_compact_open L).2⟩
  exact (h.preimage continuous_snd).continuous_indicator (φ.continuous.comp continuous_fst)

private theorem continuous_transform {W : Type} [TopologicalSpace W] [FirstCountableTopology W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) {f : W → ℂ} (hi : Integrable f μ) :
    Continuous (phaseFourier μ p f) := by
  unfold phaseFourier
  refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun y => ?_)
    (fun y => Eventually.of_forall fun x => by simp) hi.norm
    (Eventually.of_forall fun x => ?_)
  · have h : Continuous fun x => (p x y : ℂ) := continuous_subtype_val.comp
      (hp.comp (continuous_id.prodMk continuous_const))
    exact hi.aestronglyMeasurable.mul h.aestronglyMeasurable
  · have h : Continuous fun y => (p x y : ℂ) := continuous_subtype_val.comp
      (hp.comp (continuous_const.prodMk continuous_id))
    exact continuous_const.mul h

theorem continuous_frameFourier_of_integrable {f : Z → ℂ} (hi : Integrable f μ₀) :
    Continuous (F f) :=
  continuous_transform μ₀ P (continuous_adelicFramePairing σ a) hi

omit [Submodule.IsLattice ℚ L] in
private theorem shifted_box_eq (φ : SchwartzMap X ℂ) (y : Xf) (hy : y ∈ frameBox L) :
    shiftedFrameTest (frameBoxTest L φ) (0, y) = frameBoxTest L φ := by
  funext z
  have he : y + z.2 ∈ frameBox L ↔ z.2 ∈ frameBox L :=
    (frameBoxGroup L).add_mem_cancel_left hy
  simp only [shiftedFrameTest, frameBoxTest, indicator, mem_preimage, Prod.snd_add, he,
    Function.comp_apply, Prod.fst_add, zero_add]

omit [Submodule.IsLattice ℚ L] in
theorem frameFourier_eq_zero_of_notMem (φ : SchwartzMap X ℂ) (z : Z)
    (hz : z.2 ∉ finiteFrameAnnihilator σ a L) : F (frameBoxTest L φ) z = 0 := by
  by_contra h
  apply hz
  intro y hy
  have he := fourier_shiftedFrameTest b σ a (frameBoxTest L φ) (0, y) z
  rw [shifted_box_eq L φ y hy, ← Circle.coe_inv_eq_conj] at he
  have ht : ((P (0, y) z)⁻¹ : Circle) = 1 := by
    apply Subtype.ext
    exact mul_left_cancel₀ h (he.symm.trans (mul_one _).symm)
  have hp := inv_eq_one.mp ht
  simpa [adelicFramePairing, frameTracePolar, framePair] using hp

set_option maxHeartbeats 800000 in
theorem frameFourier_eq_of_mem (dx : Measure X) (μ : Measure Xf) [dx.IsAddHaarMeasure]
    [μ.IsAddHaarMeasure] (hm : dx.prod μ = μ₀) (φ : SchwartzMap X ℂ) (z : Z)
    (hz : z.2 ∈ finiteFrameAnnihilator σ a L) :
    F (frameBoxTest L φ) z = (μ.real (frameBox L) : ℂ) * realFrameFourier σ a dx φ z.1 := by
  let r := fun x : X => φ x * (unitExp
    (frameTracePolar (σ.baseChange ℝ) (realLevel σ a) x z.1) : ℂ)
  have he (x : Z) : frameBoxTest L φ x * (P x z : ℂ) =
      r x.1 * (frameBox L).indicator (fun _ => (1 : ℂ)) x.2 := by
    by_cases hx : x.2 ∈ frameBox L
    · have hp := hz x.2 hx
      rw [splitCharacter, unitExp_zero, one_mul] at hp
      simp only [frameBoxTest, indicator_of_mem (show x ∈ Prod.snd ⁻¹' frameBox L from hx),
        Function.comp_apply, adelicFramePairing, splitCharacter, hp, mul_one,
        indicator_of_mem hx, r]
    · simp [frameBoxTest, hx]
  unfold phaseFourier
  simp_rw [he]
  rw [← hm, integral_prod_mul, integral_indicator (frameBox_compact_open L).2.measurableSet,
    setIntegral_const, Complex.real_smul, mul_one, mul_comm]
  rfl

variable [IsSimpleRing B] (ha : IsUnit (a : B))

include ha in
theorem exists_realFrameFourier_schwartz (dx : Measure X) [dx.IsAddHaarMeasure]
    (φ : SchwartzMap X ℂ) : ∃ ψ : SchwartzMap X ℂ, ⇑ψ = realFrameFourier σ a dx φ := by
  let T := framePolarMap (σ.baseChange ℝ) (realLevel σ a)
  have ht : ∀ x, (∀ y, T y x = 0) → x = 0 := by
    intro x hx
    let c := finBasis ℚ (B × B × B)
    apply (extendedFrameBasis (Basis.ofEquivFun (frameDualCoordinates c σ a ha)) ℝ).equivFun.injective
    rw [map_zero]
    funext i
    rw [← frameTracePolar_dual_basis, frameTracePolar_swap]
    exact hx _
  obtain ⟨_, h⟩ := exists_pairingFourier_inversion dx T
    (frameTracePolar_swap (σ.baseChange ℝ) (realLevel σ a)) ht
  exact (h φ).1

include ha in
set_option maxHeartbeats 900000 in
/-- The Fourier transform has a Schwartz real factor and the finite annihilator indicator. -/
theorem exists_frameFourier_box (φ : SchwartzMap X ℂ) :
    ∃ ψ : SchwartzMap X ℂ, F (frameBoxTest L φ) =
      compactOpenFrameTest (finiteFrameAnnihilator σ a L) ψ := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  obtain ⟨μ, hμ, hm⟩ := exists_addHaar_prod_right dx μ₀
  obtain ⟨ψ, hψ⟩ := exists_realFrameFourier_schwartz σ a ha dx φ
  refine ⟨(μ.real (frameBox L) : ℂ) • ψ, ?_⟩
  funext z
  by_cases hz : z.2 ∈ finiteFrameAnnihilator σ a L
  · rw [frameFourier_eq_of_mem b σ a L dx μ hm φ z hz, compactOpenFrameTest,
      indicator_of_mem (show z ∈ Prod.snd ⁻¹' finiteFrameAnnihilator σ a L from hz), ← hψ]
    rfl
  · rw [frameFourier_eq_zero_of_notMem b σ a L φ z hz, compactOpenFrameTest,
      indicator_of_notMem (show z ∉ Prod.snd ⁻¹' finiteFrameAnnihilator σ a L from hz)]

include ha in
theorem isFrameFourierBox : IsFrameFourierBox b σ a L := by
  intro φ
  have hc := continuous_frameBoxTest L φ
  have hi := (isFrameRowTest_of_box b _ hc ⟨hc.measurable, L, inferInstance, φ,
    fun _ => le_rfl⟩).2.1
  have hf := continuous_frameFourier_of_integrable b σ a hi
  obtain ⟨ψ, hψ⟩ := exists_frameFourier_box b σ a L ha φ
  obtain ⟨N, hN, h⟩ := exists_frameBox_annihilator_bound σ a ha L
  refine ⟨hc, hf, hf.measurable, N, hN, ψ, fun z => ?_⟩
  rw [hψ]
  by_cases hz : z.2 ∈ finiteFrameAnnihilator σ a L
  · simp [compactOpenFrameTest, frameBoxTest, hz, h hz]
  · simp [compactOpenFrameTest, hz]

include ha in
theorem hasCompactOpenPhaseSums (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) :
    HasCompactOpenPhaseSums σ a b :=
  hasCompactOpenPhaseSums_of_boxes b σ a ha hσ hdiv fun L _ => isFrameFourierBox b σ a L ha

end Langlands.Global.WeilSiegel
