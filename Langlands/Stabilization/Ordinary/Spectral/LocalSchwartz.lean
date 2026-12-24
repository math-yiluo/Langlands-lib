import Langlands.Stabilization.Ordinary.Spectral.LocalFourier
import Langlands.Stabilization.Local.Schwartz.Coefficient

/-! # From local Schwartz classes to norm estimates on height lattices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open Module Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Ordinary.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : AddSubgroup E}

theorem rapid_iff_linear (a : Λ → ℂ) :
    Rapid (L := Λ.toIntSubmodule) a ↔ RapidlyDecreasing a := by
  classical
  constructor
  · intro h l n
    obtain ⟨C, hC⟩ := h n
    let T := l.toContinuousLinearMap
    refine ⟨‖T‖ ^ n * C, fun x => ?_⟩
    have hl : |l x| ≤ ‖T‖ * (1 + ‖x‖) :=
      (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (norm_nonneg _))
    calc
      _ ≤ (‖T‖ * (1 + ‖x‖)) ^ n * ‖a x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hl _) (norm_nonneg _)
      _ = ‖T‖ ^ n * (‖a x‖ * (1 + ‖x‖) ^ n) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC x) (by positivity)
  · intro h n
    let I := Fin (finrank ℝ E)
    let e : E ≃L[ℝ] (I → ℝ) := (finBasis ℝ E).equivFun.toContinuousLinearEquiv
    obtain ⟨C, hC⟩ := h 0 0
    choose B hB using fun i : I => h ((LinearMap.proj i).comp e.toLinearEquiv.toLinearMap) n
    let M := 1 + 2 * ‖e.symm.toContinuousLinearMap‖
    have hM : 0 ≤ M := by unfold M; positivity
    refine ⟨M ^ n * (|C| + ∑ i, |B i|), fun x => ?_⟩
    have hx : ‖x‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e x‖ := by
      have ht := e.symm.toContinuousLinearMap.le_opNorm (e x)
      change ‖e.symm (e x)‖ ≤ _ at ht
      rw [e.symm_apply_apply] at ht
      exact ht
    obtain ⟨b, hb, hbx, hba⟩ : ∃ b : ℝ, 1 ≤ b ∧ ‖e x‖ ≤ 2 * b ∧
        b ^ n * ‖a x‖ ≤ |C| + ∑ i, |B i| := by
      by_cases hs : ‖e x‖ ≤ 2
      · refine ⟨1, le_rfl, by simpa, ?_⟩
        rw [one_pow, one_mul]
        have hc : ‖a x‖ ≤ C := by simpa using hC x
        exact (hc.trans (le_abs_self _)).trans (le_add_of_nonneg_right (by positivity))
      · have hn : ¬ ∀ i, ‖e x i‖ ≤ ‖e x‖ / 2 := fun hi =>
          hs (by linarith [(pi_norm_le_iff_of_nonneg (by positivity)).mpr hi])
        obtain ⟨i, hi⟩ := not_forall.mp hn
        rw [Real.norm_eq_abs] at hi
        refine ⟨|e x i|, by linarith, by linarith, ?_⟩
        apply le_add_of_nonneg_of_le (abs_nonneg _)
        exact ((hB i x).trans (le_abs_self _)).trans
          (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hu : 1 + ‖x‖ ≤ M * b := by
      have hp := mul_le_mul_of_nonneg_left hbx (norm_nonneg e.symm.toContinuousLinearMap)
      unfold M
      linarith
    calc
      _ ≤ ‖a x‖ * (M * b) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu n) (norm_nonneg _)
      _ = M ^ n * (b ^ n * ‖a x‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hba (pow_nonneg hM n)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {D : HeightChart G Λ} {ι : Type*} (O : OrbitalChart D ι)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem finite_compact_coefficient [DiscreteTopology Λ] (T : O.compact.Q →ₗ[ℂ] ℂ)
    (q : O.compact.Q) : (Function.support (classCoefficient O T (O.ofCompact q))).Finite := by
  classical
  obtain ⟨f, rfl⟩ := O.compact.kernel.mkQ_surjective q
  have hl : IsLocallyConstant D.height := D.loc.comp (D.origin + ·)
  have hc : HasCompactSupport (f.val : G → ℂ) := f.property.2
  apply (hc.isCompact.image hl.continuous).finite_of_discrete.subset
  intro x hx
  by_contra hn
  have hs : D.slice x (D.includeTest f) = 0 := by
    apply Subtype.ext
    funext g
    change HeightChart.point x (D.height g) * f.val g = 0
    by_cases hg : f.val g = 0
    · rw [hg, mul_zero]
    have hh : D.height g ≠ x := fun h => hn ⟨g, subset_tsupport f.val hg, h⟩
    simp [HeightChart.point, hh]
  apply hx
  change T (O.compact.kernel.mkQ (D.slice x (D.includeTest f))) = 0
  rw [hs, map_zero, map_zero]

/-- Characters whose height coefficients in the given almost compact
orbital class satisfy all norm estimates. -/
def rapidCharacters (q : O.almost.Q) : Submodule ℂ (O.compact.Q →ₗ[ℂ] ℂ) where
  carrier := {T | Rapid (L := Λ.toIntSubmodule) (classCoefficient O T q)}
  zero_mem' := by
    exact Rapid.of_finite (by simp [classCoefficient, Function.support])
  add_mem' := by
    intro T U ht hu
    exact Rapid.add ht hu
  smul_mem' := by
    intro c T ht n
    obtain ⟨C, hC⟩ := ht n
    refine ⟨‖c‖ * C, fun x => ?_⟩
    change ‖c * classCoefficient O T q x‖ * _ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

theorem rapid_of_schwartz_span {π : Set (O.compact.Q →ₗ[ℂ] ℂ)} {q : O.almost.Q}
    (hq : IsSchwartzClass O π q) {T : O.compact.Q →ₗ[ℂ] ℂ} (ht : T ∈ Submodule.span ℂ π) :
    Rapid (L := Λ.toIntSubmodule) (classCoefficient O T q) :=
  show T ∈ rapidCharacters O q from
    Submodule.span_le.mpr (fun U hu => (rapid_iff_linear _).mpr (hq U hu)) ht

theorem rapid_of_compact_sub [DiscreteTopology Λ] {π : Set (O.compact.Q →ₗ[ℂ] ℂ)}
    (p : O.compact.Q) {q : O.almost.Q} (hq : IsSchwartzClass O π q)
    {T : O.compact.Q →ₗ[ℂ] ℂ} (ht : T ∈ Submodule.span ℂ π) :
    Rapid (L := Λ.toIntSubmodule) (classCoefficient O T (O.ofCompact p - q)) := by
  have hp : Rapid (L := Λ.toIntSubmodule) (classCoefficient O T (O.ofCompact p)) :=
    Rapid.of_finite (finite_compact_coefficient O T p)
  have hu : Rapid (L := Λ.toIntSubmodule) (classCoefficient O T q) :=
    rapid_of_schwartz_span O hq ht
  have hn : Rapid (L := Λ.toIntSubmodule) (fun x => -classCoefficient O T q x) := by
    simpa only [Rapid, norm_neg] using hu
  have h := hp.add hn
  unfold classCoefficient
  simp only [sub_eq_add_neg, map_add, map_neg]
  exact h

end Langlands.Stabilization.Ordinary.Spectral
