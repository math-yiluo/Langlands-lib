import Langlands.Global.HermitianKernelGrowth
import Langlands.Global.KernelLimitExtension

/-! # Integrable bounds for the periodized level kernels -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

variable {r d : ℕ}
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩

local notation "ρ" => rectangleMeasure ℚ 1 r
local notation "ν" => matrixQuotientHaar ℚ 1 r

section Bound

variable {W ι : Type*} [MeasurableSpace W] {l : Filter ι} {η : Measure W} {w : ι → W → ℂ}

/-- The weighted absolute values are bounded by integrable functions with
convergent integrals. -/
def HasKernelBound (η : Measure W) (l : Filter ι) (w : ι → W → ℂ) (g : W → ℝ) : Prop :=
  ∃ A : ι → W → ℝ, (∀ i, Integrable (A i) η) ∧ (∀ i z, g z * ‖w i z‖ ≤ A i z) ∧
    ∃ M : ℝ, Tendsto (fun i => ∫ z, A i z ∂η) l (𝓝 M)

theorem HasKernelBound.mono {g h : W → ℝ} (hh : HasKernelBound η l w h) (hle : g ≤ h) :
    HasKernelBound η l w g := by
  obtain ⟨A, hi, hA, ht⟩ := hh
  exact ⟨A, hi, fun i z => (mul_le_mul_of_nonneg_right (hle z) (norm_nonneg _)).trans (hA i z), ht⟩

theorem HasKernelBound.sum {J : Type*} (s : Finset J) (g : J → W → ℝ)
    (hg : ∀ j, HasKernelBound η l w (g j)) :
    HasKernelBound η l w (fun z => ∑ j ∈ s, g j z) := by
  unfold HasKernelBound at hg
  choose A hi ha ht using hg
  choose M hM using ht
  refine ⟨fun i z => ∑ j ∈ s, A j i z, fun i => integrable_finsetSum s (fun j _ => hi j i),
    fun i z => ?_, ∑ j ∈ s, M j, ?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => ha j i z
  · refine (tendsto_finsetSum s (fun j _ => hM j)).congr fun i => ?_
    exact (integral_finsetSum _ (fun j _ => hi j i)).symm

end Bound

/-- Replace a normalized kernel by its absolute value. -/
def absLevelKernel (k : RowVector ℚ r → ℂ) (x : RowVector ℚ r) : ℂ := ‖k x‖

theorem IsLevelApproximation.abs {ι : Type*} {l : Filter ι} {k : ι → RowVector ℚ r → ℂ}
    (hk : IsLevelApproximation l k) : IsLevelApproximation l (fun i => absLevelKernel (k i)) := by
  constructor
  · intro i
    obtain ⟨hc, hs, _, hn⟩ := hk.1 i
    refine ⟨Complex.continuous_ofReal.comp hc.norm, hs.norm.comp_left Complex.ofReal_zero, ?_, ?_⟩
    · unfold absLevelKernel
      rw [integral_complex_ofReal, hn, Complex.ofReal_one]
    · simpa [absLevelKernel] using hn
  · intro s hs
    filter_upwards [hk.2 s hs] with i hi
    intro x hx
    exact hi (show k i x ≠ 0 from fun he => hx (by simp [absLevelKernel, he]))

theorem norm_periodization_le_absLevelKernel (k : RowVector ℚ r → ℂ)
    (hc : Continuous k) (hs : HasCompactSupport k) (v : RowVector ℚ r) :
    ‖periodization ℚ r k v‖ ≤ (periodization ℚ r (absLevelKernel k) v).re := by
  have h := summable_norm_periodization ℚ r (rowDominated_of_compact hc hs) v
  unfold periodization absLevelKernel
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  exact norm_tsum_le_tsum_norm h

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ" => frameHaar b
local notation "Q" => adelicFramePhase σ a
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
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

local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier μ P

/-- Weight on triples obtained by periodizing a kernel on the full level space. -/
def frameKernelWeight (k : RowVector ℚ r → ℂ) (z : Z) :=
  periodization ℚ r k (frameLevelRow σ c a z)

theorem integrable_frameKernelWeight_mul (k : RowVector ℚ r → ℂ) (hc : Continuous k)
    (hs : HasCompactSupport k) (f : Z → ℂ) (hf : Integrable f μ) :
    Integrable (fun z => f z * frameKernelWeight σ a c k z) μ := by
  let D := quotientPeriodization ℚ r k hc (rowDominated_of_compact hc hs)
  have he (z) : frameKernelWeight σ a c k z = D (frameLevelClass σ a c z) :=
    (quotientPeriodization_mk _ _ _ _ _ _).symm
  simp_rw [he]
  exact hf.mul_bdd (c := ‖D‖) (D.continuous.comp
    (continuous_frameLevelClass σ a c)).aestronglyMeasurable (ae_of_all _ fun z => D.norm_coe_le_norm _)

variable [IsSimpleRing B]

theorem hasKernelBound_frameKernelWeight (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (f : Z → ℂ)
    (hc : Continuous f) (hf : IsFrameBoxDominated f)
    (hc' : Continuous (F f)) (hf' : IsFrameBoxDominated (F f))
    (hn : ∀ z, 0 ≤ (f z).re) {ι : Type*} {l : Filter ι} {k : ι → RowVector ℚ r → ℂ}
    (hk : IsLevelApproximation l k) :
    HasKernelBound μ l (fun i => frameKernelWeight σ a c (k i)) (fun z => (f z).re) := by
  let g := fun i z => f z * frameKernelWeight σ a c (absLevelKernel (k i)) z
  have hi (i) : Integrable (g i) μ := integrable_frameKernelWeight_mul σ a c b _
    (hk.abs.1 i).1 (hk.abs.1 i).2.1 f (isFrameRowTest_of_box b f hc hf).2.1
  refine ⟨fun i z => (g i z).re, fun i => (hi i).re, fun i z => ?_,
    (phaseIntegralSeries μ Q f).re, ?_⟩
  · have him : (frameKernelWeight σ a c (absLevelKernel (k i)) z).im = 0 := by
      unfold frameKernelWeight periodization absLevelKernel
      rw [← Complex.ofReal_tsum, Complex.ofReal_im]
    dsimp only [g]
    rw [Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_periodization_le_absLevelKernel _ (hk.1 i).1
      (hk.1 i).2.1 _) (hn z)
  · have ht := tendsto_frameKernelIntegral σ a c b ha hσ hdiv f hc hf hc' hf' hk.abs
    refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr fun i => ?_
    exact (integral_re (hi i)).symm

end Langlands.Global.WeilSiegel
