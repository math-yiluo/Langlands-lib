import Langlands.Global.HermitianPhaseTranslates
import Langlands.Global.HermitianChartKernel
import Langlands.Global.RealUnitCutoff

/-! # Extension from the chart of invertible real middle entries -/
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
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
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

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

/-- The level kernel limit for compact tests with closed support in the
open chart where the real middle coordinate is a unit. -/
def IsUnitChartKernelLimit (ξ : Measure Z) (m : ℂ) : Prop :=
  ∃ k : LevelNeighborhood r → RowVector ℚ r → ℂ, IsLevelApproximation atBot k ∧
    ∀ f : Z → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ {z | IsUnit z.1.2.1} →
      Integrable f ξ ∧ Tendsto (fun i => m * frameKernelIntegral σ a c b f (k i)) atBot
        (𝓝 (∫ x, f x ∂ξ))

theorem ae_unit_middle_frameHaar : ∀ᵐ z ∂μ₀, IsUnit z.1.2.1 :=
  ae_unit_of_scalar_translations μ₀ (fun z => z.1.2.1) measurable_fst.snd.fst
    (fun t => ((0, algebraMap ℝ A t, 0), 0)) (fun _ _ => rfl)

theorem ae_unit_middle_adelicFrameMeasure (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) [∀ i, SFinite (ν i)] (m : rationalLevels σ → ℝ) :
    ∀ᵐ z ∂adelicFrameMeasure σ a dx dw dy ν m, IsUnit z.1.2.1 := by
  have : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  apply Measure.ae_sum_iff.mpr
  intro i
  apply ae_smul_measure _ _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_frameMeasure σ a dx dw dy i)] with z hz
  exact hz.2

private theorem cutoff_support (n : ℕ) (f : Z → ℂ) :
    tsupport (fun z => (unitCutoff n z.1.2.1 : ℂ) * f z) ⊆ {z | IsUnit z.1.2.1} := by
  have h : tsupport (fun z => (unitCutoff n z.1.2.1 : ℂ) * f z) ⊆
      (fun z : Z => z.1.2.1) ⁻¹' tsupport (unitCutoff n) := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage continuous_fst.snd.fst)
    intro z hz
    exact subset_tsupport _ (fun h => hz (by simp [h]))
  exact fun _ hz => tsupport_unitCutoff n (h hz)

variable [IsSimpleRing B]

set_option maxHeartbeats 1300000 in
private theorem cutoff_error (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {L : Submodule ℤ B} [Submodule.IsLattice ℚ L]
    (ht : IsFrameFourierBox b σ a L) (f : Z → ℂ) (hc : Continuous f) (hs : HasCompactSupport f) :
    HasFrameErrorMajorant σ a b f (fun n z => (unitCutoff n z.1.2.1 : ℂ) * f z) := by
  let dx : Measure A := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := A)).IsAddHaarMeasure
  obtain ⟨p, hp, hps, hn, hF, φ, hi, hdom⟩ := ht.exists_product_majorant b σ a ha hσ hdiv dx f hc hs
  let G := frameProductTest p φ
  let v := fun n (x : A) => 1 - unitCutoff n x
  have hv (n) : Continuous (v n) := continuous_const.sub (continuous_unitCutoff n)
  have hb (n) (x : A) : v n x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (unitCutoff_mem n x).2, sub_le_self _ (unitCutoff_mem n x).1⟩
  let g := fun n (z : Z) => (v n z.1.2.1 : ℂ) * G z
  have hle (n z) : ‖g n z‖ ≤ ‖G z‖ := by
    unfold g
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n _).2
  refine ⟨g, fun n => hi.1.norm.mono' ?_ (ae_of_all _ (hle n)), fun n z => ?_, ?_,
    ⟨_, hi.1.norm, hle⟩, _, hi.2.norm, fun n t => ?_⟩
  · exact (Complex.continuous_ofReal.comp ((hv n).comp continuous_fst.snd.fst)).aestronglyMeasurable.mul
      hi.1.aestronglyMeasurable
  · dsimp only [g]
    rw [← one_sub_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hb n _).1, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (hdom z) (hb n _).1
  · filter_upwards [ae_unit_middle_frameHaar b] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [unitCutoff_eventually hz] with n he
    simp [g, v, he]
  · exact norm_framePhaseIntegral_cutoff σ a b dx p hp hps hn hF φ (v n) (hv n) (hb n) t

/-- Fourier summability excludes extra mass on the singular middle locus. -/
theorem IsUnitChartKernelLimit.extend {ξ : Measure Z} {m : ℂ} (hl : IsUnitChartKernelLimit σ a c b ξ m)
    (hξ : ∀ᵐ z ∂ξ, IsUnit z.1.2.1) (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {L : Submodule ℤ B} [Submodule.IsLattice ℚ L]
    (ht : IsFrameFourierBox b σ a L) : IsFrameKernelLimit b σ a c ξ m := by
  obtain ⟨k, hk, hl⟩ := hl
  refine isFrameKernelLimit_of_chart σ a c b (fun t h => hdiv _ (fun e => h (Subtype.ext e)))
    _ ξ m hk hl ?_
  intro f hc hs
  refine ⟨fun n z => (unitCutoff n z.1.2.1 : ℂ) * f z, fun n => ⟨?_, hs.mul_left,
    cutoff_support n f⟩, fun z => by simp, fun n z => ?_, ?_, cutoff_error σ a b ha hσ hdiv ht f hc hs⟩
  · exact (Complex.continuous_ofReal.comp ((continuous_unitCutoff n).comp continuous_fst.snd.fst)).mul hc
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (unitCutoff_mem n _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (unitCutoff_mem n _).2
  · filter_upwards [hξ] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [unitCutoff_eventually hz] with n he
    simp [he]

end Langlands.Global.WeilSiegel
