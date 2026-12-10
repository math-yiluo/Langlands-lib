import Langlands.Representation.RealReductive.IwasawaNilpotentRemainderBound
import Langlands.Representation.RealReductive.IwasawaProjectionDerivative
import Langlands.Representation.RealReductive.SphericalXiReflection

/-! # A quantitative averaging inequality for the normalized spherical function -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K
local notation "𝔫" => R.iwasawaNilpotentSpace (d.direction : R.lieAlgebra)

/-- The spherical function at `exp(-X)` with its dominant exponential removed. -/
def normalizedSphericalXi (X : d.split) : ℝ :=
  Real.exp (d.rho X) * sphericalXi d (R.exp (-(X : R.lieAlgebra)))

theorem continuous_normalizedSphericalXi : Continuous d.normalizedSphericalXi :=
  d.rho.continuous_of_finiteDimensional.rexp.mul
    ((continuous_sphericalXi d).comp (R.continuous_exp.comp continuous_subtype_val.neg))

theorem normalizedSphericalXi_pos (X : d.split) : 0 < d.normalizedSphericalXi X :=
  mul_pos (Real.exp_pos _) (sphericalXi_pos d _)

private theorem abs_log_sphericalXi_mul_left_le_modulus (g x : G) :
    |Real.log (sphericalXi d (g * x)) - Real.log (sphericalXi d x)| ≤
      d.iwasawaLogModulus g⁻¹ := by
  have h := d.abs_log_sphericalXi_mul_sub_le x⁻¹ g⁻¹
  rw [← mul_inv_rev, sphericalXi_inv d (g * x), sphericalXi_inv d x] at h
  exact h

private theorem exists_sphericalIncrement_mean_bound {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    (z : d.split) :
    ∃ B s₀ : ℝ, 0 < B ∧ ∀ (X : d.split) (s : ℝ), s₀ ≤ s → (∀ i, s ≤ α i X) →
      (∫ k : K, d.sphericalIncrementWeight z k *
        d.normalizedSphericalXi (X + d.sphericalIncrement z k) ∂dk) ≤
      Real.exp (B * Real.exp (-s)) * d.normalizedSphericalXi X := by
  let g (k : K) : G := (k : G) * R.exp (-(z : R.lieAlgebra))
  have hg : Continuous g := continuous_subtype_val.mul_const _
  obtain ⟨M, hM, hrem⟩ :=
    d.exists_iwasawaNilpotentRemainder_exp_bound b α hroot (isCompact_range hg)
  obtain ⟨C, ε, hC, hε, hmod⟩ := d.exists_iwasawaLogModulus_exp_bound
  have htend : Tendsto (fun s : ℝ => M * Real.exp (-s)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (htend (gt_mem_nhds hε))
  refine ⟨C * M, s₀, mul_pos hC hM, ?_⟩
  intro X s hs hsX
  let a := R.exp (-(X : R.lieAlgebra))
  let aₖ (k : K) := R.exp (-((X + d.sphericalIncrement z k : d.split) : R.lieAlgebra))
  let ξ := sphericalXi d (R.exp (-(z : R.lieAlgebra)))
  let E := C * M * Real.exp (-s)
  have hξ : 0 < ξ := sphericalXi_pos d _
  have hcomp (k : K) :
      sphericalXi d (aₖ k) ≤ Real.exp E * sphericalXi d (a * g k) := by
    obtain ⟨Y, hY, hnorm⟩ := hrem X s hsX (g k) ⟨k, rfl⟩
    have hsplit : sphericalXi d (a * g k) = sphericalXi d (R.exp Y * aₖ k) := by
      have hA : (d.projection (g k) - X : d.split) =
          -(X + d.sphericalIncrement z k) := by
        change d.projection (g k) - X = -(X + -d.projection (g k))
        abel
      dsimp only [a]
      rw [d.exp_neg_mul_eq_nilpotentRemainder, ← hY, hA, NegMemClass.coe_neg,
        sphericalXi_mul_compact]
    have hlog := d.abs_log_sphericalXi_mul_left_le_modulus (R.exp Y) (aₖ k)
    rw [← R.exp_neg, ← hsplit, abs_sub_comm] at hlog
    have hsmall : ‖(-Y : R.lieAlgebra)‖ < ε := by
      rw [norm_neg]
      exact hnorm.trans_lt (hs₀ s hs)
    have hbound : Real.log (sphericalXi d (aₖ k)) - Real.log (sphericalXi d (a * g k)) ≤ E :=
      (le_abs_self _).trans (hlog.trans ((hmod _ hsmall).trans (by
        dsimp only [E]
        rw [norm_neg, mul_assoc]
        exact mul_le_mul_of_nonneg_left hnorm hC.le)))
    have he := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hbound)
    rwa [Real.exp_add, Real.exp_log (sphericalXi_pos d _), Real.exp_log (sphericalXi_pos d _)] at he
  have hvalue (k : K) :
      d.sphericalIncrementWeight z k * d.normalizedSphericalXi (X + d.sphericalIncrement z k) =
      (Real.exp (d.rho X) / ξ) * sphericalXi d (aₖ k) := by
    dsimp only [sphericalIncrementWeight, normalizedSphericalXi, iwasawaWeight]
    rw [map_add, show d.rho (d.sphericalIncrement z k) = -d.rho (d.projection (g k)) from
      map_neg d.rho _, Real.exp_add, Real.exp_neg]
    change (Real.exp (d.rho (d.projection (g k))) / ξ) *
      (Real.exp (d.rho X) * (Real.exp (d.rho (d.projection (g k))))⁻¹ *
        sphericalXi d (aₖ k)) = (Real.exp (d.rho X) / ξ) * sphericalXi d (aₖ k)
    field_simp [Real.exp_ne_zero, hξ.ne']
  have hleft : Continuous (fun k : K => (Real.exp (d.rho X) / ξ) * sphericalXi d (aₖ k)) :=
    continuous_const.mul ((continuous_sphericalXi d).comp (R.continuous_exp.comp
      ((continuous_subtype_val.comp (continuous_const.add
        (d.continuous_sphericalIncrement z))).neg)))
  have hright : Continuous
      (fun k : K => (Real.exp (d.rho X) / ξ * Real.exp E) * sphericalXi d (a * g k)) :=
    continuous_const.mul ((continuous_sphericalXi d).comp (continuous_const.mul hg))
  simp_rw [hvalue]
  calc
    _ ≤ ∫ k : K, (Real.exp (d.rho X) / ξ * Real.exp E) * sphericalXi d (a * g k) ∂dk := by
      apply integral_mono
      · exact hleft.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact hright.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · intro k
        dsimp only
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcomp k) (div_nonneg (Real.exp_nonneg _) hξ.le)
    _ = _ := by
      simp_rw [g, ← mul_assoc a]
      rw [integral_const_mul, integral_sphericalXi_mul_compact_mul, normalizedSphericalXi]
      change (Real.exp (d.rho X) / ξ * Real.exp E) * (sphericalXi d a * ξ) =
        Real.exp E * (Real.exp (d.rho X) * sphericalXi d a)
      field_simp [hξ.ne']

/-- The average of the two opposite translates under the weighted increment law. -/
def symmetricSphericalIncrementAverage (z : d.split) (F : d.split → ℝ) : ℝ :=
  ∫ k : K, d.sphericalIncrementWeight z k *
    ((F (d.sphericalIncrement z k) + F (-d.sphericalIncrement z k)) / 2) ∂dk

theorem exists_symmetricSphericalIncrement_mean_bound {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hroot : ∀ i (H : d.split),
      ⁅(H : R.lieAlgebra), (b i : R.lieAlgebra)⁆ = α i H • (b i : R.lieAlgebra))
    (z : d.split) :
    ∃ B s₀ : ℝ, 0 < B ∧ ∀ (X : d.split) (s : ℝ), s₀ ≤ s → (∀ i, s ≤ α i X) →
      d.symmetricSphericalIncrementAverage z (fun u => d.normalizedSphericalXi (X + u)) ≤
        Real.exp (B * Real.exp (-s)) * d.normalizedSphericalXi X := by
  obtain ⟨Bpos, spos, hBpos, hpos⟩ := d.exists_sphericalIncrement_mean_bound b α hroot z
  obtain ⟨Bneg, sneg, _, hneg⟩ := d.exists_sphericalIncrement_mean_bound b α hroot (-z)
  refine ⟨max Bpos Bneg, max spos sneg, hBpos.trans_le (le_max_left _ _), ?_⟩
  intro X s hs hα
  let F (u : d.split) := d.normalizedSphericalXi (X + u)
  have hF : Continuous F := d.continuous_normalizedSphericalXi.comp (continuous_const.add continuous_id)
  have hweight (u : K → d.split) (hu : Continuous u) :
      Integrable (fun k : K => d.sphericalIncrementWeight z k * F (u k)) dk :=
    ((d.continuous_sphericalIncrementWeight z).mul (hF.comp hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold symmetricSphericalIncrementAverage
  change (∫ k : K, d.sphericalIncrementWeight z k *
      ((F (d.sphericalIncrement z k) + F (-d.sphericalIncrement z k)) / 2) ∂dk) ≤ _
  simp_rw [mul_div_assoc', mul_add, integral_div]
  have hminus : Integrable (fun k : K => d.sphericalIncrementWeight z k *
      F (-d.sphericalIncrement z k)) dk :=
    hweight (fun k => -d.sphericalIncrement z k) (d.continuous_sphericalIncrement z).neg
  rw [integral_add (hweight _ (d.continuous_sphericalIncrement z)) hminus,
    d.integral_sphericalIncrement_neg z F hF (fun u => (d.normalizedSphericalXi_pos (X + u)).le)]
  have hmax (B : ℝ) (hB : B ≤ max Bpos Bneg) :
      Real.exp (B * Real.exp (-s)) * d.normalizedSphericalXi X ≤
        Real.exp (max Bpos Bneg * Real.exp (-s)) * d.normalizedSphericalXi X :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB
      (Real.exp_nonneg _))) (d.normalizedSphericalXi_pos X).le
  have hp := (hpos X s ((le_max_left _ _).trans hs) hα).trans (hmax _ (le_max_left _ _))
  have hm := (hneg X s ((le_max_right _ _).trans hs) hα).trans (hmax _ (le_max_right _ _))
  dsimp only [F]
  linarith

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
