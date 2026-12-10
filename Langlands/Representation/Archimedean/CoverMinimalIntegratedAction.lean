import Langlands.Representation.Archimedean.CoverMinimalContinuousAction
import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialIntegral

/-! # Integrating the continuous compact action of a lifted minimal pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Module Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "H" => P.coverSplitCoordinate p hp hP
local notation "A" => P.coverMinimalCompactAction p hp hP
local notation "w" => P.coverMinimalSplitWeight p hp hP

include hp in
private theorem integratedActionCompact : CompactSpace K :=
  isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
  (b : C(E, ℂ)) (hb : HasCompactSupport b)

include hb in
/-- The compactly supported integrand for the continuous compact action is Bochner integrable. -/
theorem integrable_coverMinimalCompactAction_smul (ν : P.ComplexDual) (f : C(K, V)) :
    letI : CompactSpace K := integratedActionCompact (R := R) p hp
    Integrable (fun g => b g • A ν g f) μ := by
  let := integratedActionCompact (R := R) p hp
  have he : Continuous (fun g : E => (ν, g, f)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have h := (P.continuous_coverMinimalCompactAction p hp hP).comp he
  exact (b.continuous.smul h).integrable_of_hasCompactSupport hb.smul_right

/-- A compactly supported test function acts by a bounded operator on continuous
compact sections. -/
def coverMinimalIntegratedAction [CompleteSpace V] (ν : P.ComplexDual) :
    C(K, V) →L[ℂ] C(K, V) :=
  let := integratedActionCompact (R := R) p hp
  let u : C(E, C(K, ℂ)) := ContinuousMap.curry
    ⟨fun x => w ν (x.1⁻¹ * (x.2 : E)),
      (w ν).continuous.comp (continuous_fst.inv.mul
        (continuous_subtype_val.comp continuous_snd))⟩
  have hu : Integrable (fun g => ‖b g‖ * ‖u g‖) μ :=
    (b.continuous.norm.mul u.continuous.norm).integrable_of_hasCompactSupport hb.norm.mul_right
  LinearMap.mkContinuous
    { toFun := fun f => ∫ g, b g • A ν g f ∂μ
      map_add' := fun f f' => by
        simpa only [map_add, smul_add] using
          integral_add (P.integrable_coverMinimalCompactAction_smul p hp hP μ b hb ν f)
            (P.integrable_coverMinimalCompactAction_smul p hp hP μ b hb ν f')
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, map_smul, smul_comm (b _) c, integral_smul] }
    (∫ g, ‖b g‖ * ‖u g‖ ∂μ) fun f => by
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le (hu.mul_const ‖f‖)
      refine Filter.Eventually.of_forall fun g => ?_
      rw [norm_smul, mul_assoc]
      gcongr
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro k
      rw [coverMinimalCompactAction_apply, norm_smul]
      exact mul_le_mul ((u g).norm_coe_le_norm k) (f.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)

variable [CompleteSpace V]

/-- Evaluation commutes with the integral of the compact action. -/
theorem coverMinimalIntegratedAction_apply (ν : P.ComplexDual) (f : C(K, V)) (k : K) :
    P.coverMinimalIntegratedAction p hp hP μ b hb ν f k =
      ∫ g, b g • A ν g f k ∂μ := by
  let := integratedActionCompact (R := R) p hp
  change (∫ g, b g • A ν g f ∂μ) k = _
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply] using
    ((ContinuousMap.evalCLM ℂ (M := V) k).integral_comp_comm
      (P.integrable_coverMinimalCompactAction_smul p hp hP μ b hb ν f)).symm

private def orbitAtOne (f : C(K, V)) : C(E, V) :=
  ⟨fun g => A 0 g f 1, by
    simp only [coverMinimalCompactAction_apply, Subgroup.coe_one, mul_one]
    exact ((w 0).continuous.comp continuous_inv).smul
      (f.continuous.comp ((P.continuous_coverCompactCoordinate p hp hP).comp continuous_inv))⟩

local notation "B" => Module.finBasis ℝ P.splitPart

private def exponentialCoordinate (i : Fin (Module.finrank ℝ P.splitPart)) : C(E, ℂ) :=
  ⟨fun g => -(Basis.repr B (H g⁻¹) i : ℂ),
    (Complex.continuous_ofReal.comp
      (((Basis.coord B i).continuous_of_finiteDimensional).comp
        ((continuous_fst.comp
          (continuous_snd.comp (P.coverKANHomeomorph p hp hP).symm.continuous)).comp
          continuous_inv))).neg⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem sum_exponentialCoordinate (ν : P.ComplexDual) (g : E) :
    ∑ i, ComplexDual.coordinates P ν i * exponentialCoordinate P p hp hP i g = -ν (H g⁻¹) := by
  have h := congrArg ν (Basis.sum_repr B (H g⁻¹))
  rw [map_sum] at h
  rw [← h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ν (B i) * -(Basis.repr B (H g⁻¹) i : ℂ) = -ν (Basis.repr B (H g⁻¹) i • B i)
  rw [map_smul, Complex.real_smul, mul_neg, mul_comm (ν (B i))]

variable [MeasurableMul E] [μ.IsMulLeftInvariant]

local notation "I" => P.coverMinimalIntegratedAction p hp hP μ b hb

private theorem integratedAction_eq_exponentialIntegral (ν : P.ComplexDual) (f : C(K, V)) :
    letI : CompactSpace K := integratedActionCompact (R := R) p hp
    I ν f = ContinuousMap.compCLM ℂ V (⟨Inv.inv, continuous_inv⟩ : C(K, K))
      (exponentialIntegral μ (exponentialCoordinate P p hp hP)
        (compactTranslateAmplitude («K» := K) b (orbitAtOne P p hp hP f))
        (ComplexDual.coordinates P ν)) := by
  let := integratedActionCompact (R := R) p hp
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let a := compactTranslateAmplitude («K» := K) b (orbitAtOne P p hp hP f)
  let q := exponentialCoordinate P p hp hP
  let c : C(E, ℂ) := ⟨fun g => Complex.exp (∑ i, ComplexDual.coordinates P ν i * q i g),
    Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (q i).continuous)⟩
  have hi : Integrable (fun g => c g • a g) μ :=
    (c.continuous.smul a.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_compactTranslateAmplitude («K» := K) b _ hb).smul_left
  ext k
  rw [coverMinimalIntegratedAction_apply]
  change (∫ g, b g • A ν g f k ∂μ) =
    ContinuousMap.evalCLM ℂ (M := V) k⁻¹ (∫ g, c g • a g ∂μ)
  rw [← (ContinuousMap.evalCLM ℂ k⁻¹).integral_comp_comm hi,
    ← integral_mul_left_eq_self (μ := μ) (fun g => b g • A ν g f k) (k : E)]
  apply integral_congr_ae
  filter_upwards with x
  change b ((k : E) * x) • A ν ((k : E) * x) f k =
    c x • (b (((k⁻¹ : K) : E)⁻¹ * x) • A 0 x f 1)
  have hweight : w ν x⁻¹ = c x * w 0 x⁻¹ := by
    change Complex.exp (-(ν (H x⁻¹) + (P.rho (H x⁻¹) : ℂ))) =
      Complex.exp (∑ i, ComplexDual.coordinates P ν i * q i x) *
        Complex.exp (-(0 + (P.rho (H x⁻¹) : ℂ)))
    rw [sum_exponentialCoordinate, zero_add, neg_add, Complex.exp_add]
  simp only [Subgroup.coe_inv, inv_inv, coverMinimalCompactAction_apply, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one, Subgroup.coe_one, hweight, mul_smul]
  exact smul_comm _ _ _

/-- For each continuous compact section, the orbit of a compactly supported
test function is entire in the induction parameter in the supremum topology. -/
theorem differentiable_coverMinimalIntegratedAction (f : C(K, V)) :
    letI : CompactSpace K := integratedActionCompact (R := R) p hp
    Differentiable ℂ (fun ν => I ν f) := by
  let := integratedActionCompact (R := R) p hp
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  simp_rw [integratedAction_eq_exponentialIntegral P p hp hP μ b hb]
  exact (ContinuousMap.compCLM ℂ V (⟨Inv.inv, continuous_inv⟩ : C(K, K))).differentiable.comp
    ((differentiable_exponentialIntegral μ _ _
      (hasCompactSupport_compactTranslateAmplitude («K» := K) b _ hb)).comp
        (ComplexDual.coordinates P).toLinearMap.toContinuousLinearMap.differentiable)

end Langlands.RealReductive.ParabolicPair
