import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentShiftStatement

/-! # Reconstructing Jacquet integrals from determinant moments -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Set Filter Module

universe u v b

namespace MomentShift

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

private theorem shift_cone (P : ParabolicPair R) (r t : ℝ) :
    ∃ j : ℕ, ∀ x ∈ P.positiveConeTranslate r,
      x + P.determinantShift j ∈ P.positiveConeTranslate t := by
  obtain ⟨j, hj⟩ := (P.eventually_add_determinantShift 0 (t - r)).exists
  rw [zero_add] at hj
  refine ⟨j, fun x hx α hα H hH => ?_⟩
  change t < (x H + P.determinantShift j H).re
  rw [Complex.add_re]
  linarith [hj α hα H hH, hx α hα H hH]

private theorem common_cone {ι : Type*} [Fintype ι] (s : ι → ℝ) (j : ℕ) :
    ∃ a : ℝ, ∀ x ∈ P.positiveConeTranslate a, ∀ i,
      x + P.determinantShift j ∈ P.positiveConeTranslate (s i) := by
  suffices h : ∀ᶠ a : ℝ in atTop, ∀ i, ∀ α ∈ P.positiveRoots, ∀ H,
      P.IsTraceDual α H → s i - (P.determinantShift j H).re ≤ a by
    obtain ⟨a, ha⟩ := h.exists
    refine ⟨a, fun x hx i α hα H hH => ?_⟩
    change s i < (x H + P.determinantShift j H).re
    rw [Complex.add_re]
    exact sub_lt_iff_lt_add.mp ((ha i α hα H hH).trans_lt (hx α hα H hH))
  refine eventually_all.mpr fun i => ?_
  refine (eventually_all_finite P.positiveRoots_finite).mpr fun α _ => ?_
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  filter_upwards [eventually_ge_atTop (s i - (P.determinantShift j H).re)] with a ha D hD
  rwa [hD.unique hH]

variable [MeasurableSpace G] {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)

private theorem partition_integrand {ι : Type*} [Fintype ι] {j : ℕ}
    {e f : ι → P.nilradicalCoeffSpace j}
    (h : ∀ k : R.maximalCompact, ∑ i, (e i).val k * (f i).val k = 1)
    (x : P.ComplexDual) (F : P.normalizedInductionSmooth σ 0) (n : c.domain) :
    (∑ i, (e i).val (n.val⁻¹ * c.long) * integrand c χ ω
      (flatTransport σ 0 (x + P.determinantShift j)
        (flatTransport σ (0 + P.determinantShift j) 0 (momentLift σ 0 (f i) F))) n) =
      integrand c χ ω (flatTransport σ 0 x F) n := by
  have he := congrArg (fun H => integrand c χ ω H n)
    (sum_momentMul_momentLift σ x h (flatTransport σ 0 x F))
  simpa only [integrand, Submodule.coe_sum, Finset.sum_apply, momentMul_apply,
    momentLift_flatTransport, flatTransport_trans, map_sum, map_smul, smul_eq_mul,
    Finset.sum_mul, mul_assoc] using he

end MomentShift

open MomentShift

theorem jacquetMomentShift : JacquetMomentShift.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R P U c χ σ ω h F r
  obtain ⟨t, ht⟩ := h
  obtain ⟨j, hj⟩ := shift_cone P r t
  let e := finBasis ℂ (P.nilradicalCoeffSpace j)
  obtain ⟨f, hf⟩ := P.exists_coeff_partition j e
  let H := fun i => flatTransport σ (0 + P.determinantShift j) 0 (momentLift σ 0 (f i) F)
  choose J ha s hs using fun i => ht j (e i) (H i)
  obtain ⟨a, hA⟩ := common_cone (P := P) s j
  refine ⟨fun x => ∑ i, J i (x + P.determinantShift j), ?_, a, ?_⟩
  · intro p hp z hz
    let q := fun w => p w + P.determinantShift j
    have hq : ParameterLine q := by
      obtain ⟨x, d, rfl⟩ := hp
      exact ⟨x + P.determinantShift j, d, funext fun w => add_right_comm _ _ _⟩
    exact Finset.analyticAt_fun_sum _ fun i _ => ha i q hq z (hj (p z) hz)
  · intro x hx
    let g := fun i (n : c.domain) => (e i).val (n.val⁻¹ * c.long) *
      integrand c χ ω (flatTransport σ 0 (x + P.determinantShift j) (H i)) n
    have hJ (i) : Integrable (g i) c.μ ∧
        J i (x + P.determinantShift j) = ∫ n, g i n ∂c.μ :=
      hs i _ (hA x hx i)
    calc
      _ = ∑ i, ∫ n, g i n ∂c.μ := Finset.sum_congr rfl fun i _ => (hJ i).2
      _ = ∫ n, ∑ i, g i n ∂c.μ := (integral_finsetSum _ fun i _ => (hJ i).1).symm
      _ = _ := by
        congr 1
        exact funext (partition_integrand c χ σ ω hf x F)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
