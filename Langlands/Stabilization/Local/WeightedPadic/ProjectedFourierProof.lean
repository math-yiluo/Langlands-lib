import Langlands.Stabilization.Local.WeightedPadic.ProjectedFourier
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Stabilization.Local.HeightCutoffProof
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier localization for a finite sum of descended characters -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral

universe u v w t

private theorem localized_support {A : Type u} {G : Type v} {R : Type w} [Fintype R]
    {B : R → Type t} (q : G → A) (q' : ∀ m, G → B m) (d : R → ℂ) (c : R → G → ℂ)
    (S : ∀ m, Finset (B m)) (b : A → ℂ)
    (hp : ∀ m Y, d m ≠ 0 → c m Y ≠ 0 → q' m Y ∈ S m)
    (hi : ∀ m, d m ≠ 0 → Function.Injective fun Y => (q Y, q' m Y))
    (hb : (Function.support b).Finite) :
    (Function.support fun Y => b (q Y) * ∑ m, d m * c m Y).Finite := by
  let T (m : R) := {Y | b (q Y) ≠ 0 ∧ d m * c m Y ≠ 0}
  have hT (m : R) : (T m).Finite := by
    by_cases hd : d m = 0
    · simp [T, hd]
    refine ((hb.prod (S m).finite_toSet).preimage (hi m hd).injOn).subset ?_
    rintro Y ⟨hy, hc⟩
    exact ⟨hy, hp m Y hd (right_ne_zero_of_mul hc)⟩
  refine (Set.finite_iUnion hT).subset ?_
  intro Y hY
  obtain ⟨hy, hs⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hY)
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact Set.mem_iUnion.mpr ⟨m, hy, hm⟩

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {EL : Type v} [AddCommGroup EL] [Module ℝ EL] {ΓL : AddSubgroup EL}

private theorem phase_norm (Y : ΓL) (ν : RealTorus ΓL) : ‖phase Y ν‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem combine_series {R : Type w} [Fintype R] (d : R → ℂ) (c : R → ΓL → ℂ)
    (W : RealTorus ΓL → ℂ) (hc : ∀ m, Summable fun Y => ‖c m Y‖)
    (hW : ∀ ν, W ν = ∑ m, d m * ∑' Y, c m Y * phase Y ν) :
    (Summable fun Y => ‖∑ m, d m * c m Y‖) ∧
    ∀ ν, HasSum (fun Y => (∑ m, d m * c m Y) * phase Y ν) (W ν) := by
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun Y => norm_sum_le _ _) (summable_sum fun m _ => ?_)
    simp_rw [norm_mul]
    exact (hc m).mul_left _
  intro ν
  have ht (m : R) : Summable fun Y => c m Y * phase Y ν := by
    apply Summable.of_norm
    simpa only [norm_mul, phase_norm, mul_one] using hc m
  rw [hW]
  simp_rw [Finset.sum_mul, mul_assoc]
  exact hasSum_sum fun m _ => (ht m).hasSum.mul_left (d m)

/-- The coefficient at `X` retains precisely those terms whose height projects to `X`. -/
private theorem projected_coefficient (σ : Measure (RealTorus Λ))
    [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]
    (q : ΓL →+ Λ) (ι : RealTorus Λ →+ RealTorus ΓL) (C : ΓL → ℂ) (W : RealTorus ΓL → ℂ)
    (hΛ : FullLattice Λ) (hΓ : FullLattice ΓL)
    (hd : ∀ Y μ, phase Y (ι μ) = phase (q Y) μ) (hc : Summable fun Y => ‖C Y‖)
    (hW : ∀ ν, HasSum (fun Y => C Y * phase Y ν) (W ν)) (ν : RealTorus ΓL) (X : Λ) :
    HasSum (fun Y => C Y * phase Y ν * (if q Y = X then 1 else 0))
      (∫ μ, phase (-X) μ * W (ν + ι μ) ∂σ) := by
  have : Countable ΓL := by
    obtain ⟨n, e, rfl⟩ := hΓ
    exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range e)))
  let F (Y : ΓL) (μ : RealTorus Λ) := C Y * phase Y ν * phase (q Y - X) μ
  have hf (μ : RealTorus Λ) : HasSum (fun Y => F Y μ) (phase (-X) μ * W (ν + ι μ)) := by
    refine ((hW (ν + ι μ)).mul_left (phase (-X) μ)).congr_fun fun Y => ?_
    dsimp only [F]
    rw [phase_add, hd, ← phase_sub_height]
    ac_rfl
  have hi : HasSum (fun Y => ∫ μ, F Y μ ∂σ) (∫ μ, phase (-X) μ * W (ν + ι μ) ∂σ) := by
    refine hasSum_integral_of_dominated_convergence (fun Y _ => ‖C Y‖)
      (fun Y => (continuous_const.mul (phase_continuous (q Y - X))).aestronglyMeasurable)
      (fun Y => Filter.Eventually.of_forall fun μ => ?_) (Filter.Eventually.of_forall fun _ => hc)
      (integrable_const _) (Filter.Eventually.of_forall hf)
    simp [F, phase_norm]
  refine hi.congr_fun fun Y => ?_
  simp only [F, integral_const_mul, integral_phase hΛ σ, sub_eq_zero]

/-- Fourier localization in Waldspurger §6.4 (8) for the nonarchimedean height lattices. -/
theorem projectedFourier : ProjectedFourierStatement.{u, v, w, t} := by
  intro E _ _ Λ EL _ _ ΓL σ _ _ q ι R _ B _ q' d c S W b hΛ hΓ hd hc hW hp hi hb
  have hs := localized_support q (fun m => q' m) d c S b hp hi hb
  refine ⟨hs, fun ν => ?_⟩
  let C (Y : ΓL) := ∑ m, d m * c m Y
  obtain ⟨hC, hseries⟩ := combine_series d c W hc hW
  let J (X : Λ) := ∫ μ, phase (-X) μ * W (ν + ι μ) ∂σ
  have hX := projected_coefficient σ q ι C W hΛ hΓ hd hC hseries ν
  have hsum : HasSum (fun Y => b (q Y) * C Y * phase Y ν) (∑ X ∈ hb.toFinset, b X * J X) := by
    refine (hasSum_sum (s := hb.toFinset) (fun X _ => (hX X).mul_left (b X))).congr_fun ?_
    intro Y
    rw [Finset.sum_eq_single (q Y)]
    · simp [mul_assoc]
    · intro X _ hne
      simp [Ne.symm hne]
    · intro hq
      have hz : b (q Y) = 0 := by simpa using hq
      simp [hz]
  change (∑ᶠ X, b X * J X) = ∑ᶠ Y, b (q Y) * C Y * phase Y ν
  rw [finsum_eq_sum_of_support_subset _ (s := hb.toFinset) (by
    rw [Set.Finite.coe_toFinset]
    exact Function.support_mul_subset_left b J), ← hsum.tsum_eq]
  exact tsum_eq_finsum (hs.subset (Function.support_mul_subset_left _ _))

end Langlands.Stabilization.Local.WeightedPadic
