import Langlands.Global.HermitianFrameDilation

/-! # Adelic frame measures and their finite box tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ) (c : ℝ)

/-- Sum of products of the real chart measure and the finite orbital measure. -/
def adelicFrameMeasure : Measure (X × Xf) :=
  Measure.sum fun i => ENNReal.ofReal (m i) • (frameMeasure σ a dx dw dy i).prod (ν i)

/-- The separated test with finite part the lattice box. -/
def frameBoxTest (φ : X → ℂ) : X × Xf → ℂ :=
  (Prod.snd ⁻¹' frameBox L).indicator (φ ∘ Prod.fst)

variable [Submodule.IsLattice ℚ L]

private theorem measurable_frameBox : MeasurableSet (frameBox L) := by
  have hu := (RationalLattice.isCompact_isOpen_completedIntegralLattice L).2
  let : BorelSpace Bf := ⟨rfl⟩
  exact hu.measurableSet.prod (hu.measurableSet.prod hu.measurableSet)

variable [∀ i, SFinite (ν i)]

/-- Projection after restriction to the finite box recovers the weighted real measure. -/
theorem map_restrict_adelicFrameMeasure :
    ((adelicFrameMeasure σ a dx dw dy ν m).restrict (Prod.snd ⁻¹' frameBox L)).map Prod.fst =
      frameMeasureSum σ a dx dw dy L ν m := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
    adelicFrameMeasure, frameMeasureSum, Measure.sum_apply _
      ((measurable_fst hs).inter (measurable_snd (measurable_frameBox L))), Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, Measure.smul_apply,
    show (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' frameBox L : Set (X × Xf)) = s ×ˢ frameBox L from rfl,
    Measure.prod_prod, smul_eq_mul, smul_eq_mul, mul_comm _ (ν i (frameBox L)), mul_assoc]

theorem integral_adelicFrameMeasure_box {φ : X → ℂ} (hφ : StronglyMeasurable φ) :
    ∫ p, frameBoxTest L φ p ∂adelicFrameMeasure σ a dx dw dy ν m =
      ∫ x, φ x ∂frameMeasureSum σ a dx dw dy L ν m := by
  rw [frameBoxTest, integral_indicator (measurable_snd (measurable_frameBox L)),
    ← map_restrict_adelicFrameMeasure, integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
  rfl

omit [Submodule.IsLattice ℚ L] [∀ i, SFinite (ν i)] in
theorem restrict_frameMeasureSum :
    (frameMeasureSum σ a dx dw dy L ν m).restrict {p : X | IsUnit p.2.1} =
      frameMeasureSum σ a dx dw dy L ν m := by
  have : Countable B := (Module.finBasis ℚ B).equivFun.injective.countable
  apply Measure.restrict_eq_self_of_ae_mem
  apply Measure.ae_sum_iff.mpr
  intro i
  exact ae_smul_measure ((ae_frameMeasure σ a dx dw dy i).mono fun _ h => h.2) _

private theorem finite_compacts_of_temperate {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h : μ.HasTemperateGrowth) :
    IsFiniteMeasureOnCompacts μ := by
  obtain ⟨k, hk⟩ := h.exists_integrable
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine lt_of_le_of_lt (measure_mono ?_)
    (hk.measure_ge_lt_top (by positivity : 0 < (1 + |R|) ^ (-(k : ℝ))))
  intro x hx
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_right ((hR x hx).trans (le_abs_self R)) _) (by simp)

/-- A bound for the difference of the adelic integrals on the transformed
box tests suffices for the two stabilizer comparisons. -/
theorem masses_eq_of_adelicFrameMeasure [IsSimpleRing B]
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hσ : σ.IsSecondKind) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (hm : ∀ i, 0 ≤ m i) (hc : 0 ≤ c)
    (hg : (frameMeasureSum σ a dx dw dy L ν m).HasTemperateGrowth)
    (hg' : (frameMeasureSum σ a dx dw dy L ν (fun _ => c)).HasTemperateGrowth)
    (hbound : ∀ φ : SchwartzMap X ℂ, ∃ M : ℝ, ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u,
      ‖(∫ p, frameBoxTest L (frameAction σ a t u φ) p ∂adelicFrameMeasure σ a dx dw dy ν m) -
        ∫ p, frameBoxTest L (frameAction σ a t u φ) p
          ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => c)‖ ≤ M) : m a = c ∧ m 0 = c := by
  let := finite_compacts_of_temperate hg
  let := finite_compacts_of_temperate hg'
  refine masses_eq_of_frameMeasures σ a dx dw dy L ν m c hσ h1 hν ha hz hfa hfz hm hc _ _
    (restrict_frameMeasureSum σ a dx dw dy L ν m)
    (restrict_frameMeasureSum σ a dx dw dy L ν (fun _ => c)) ?_
  intro φ
  obtain ⟨M, hM⟩ := hbound φ
  refine ⟨M, fun t ht u => ?_⟩
  have hφ := (frameAction_continuous σ a t u φ.continuous).stronglyMeasurable
  unfold frameDiscrepancy
  rw [← integral_adelicFrameMeasure_box σ a dx dw dy L ν m hφ,
    ← integral_adelicFrameMeasure_box σ a dx dw dy L ν (fun _ => c) hφ]
  exact hM t ht u

end Langlands.Global.WeilSiegel
