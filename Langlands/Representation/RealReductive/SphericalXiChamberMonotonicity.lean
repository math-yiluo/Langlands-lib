import Langlands.Representation.RealReductive.IwasawaLogDerivativeTrace
import Langlands.Representation.RealReductive.SphericalXiQuantitativeMean
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Monotonicity of the normalized spherical function in chamber directions -/

noncomputable section

open MeasureTheory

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

private theorem rho_projection_exp_neg_le {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (X : d.split), ⁅(X : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i X • (b i : R.lieAlgebra))
    (g : G) (Z : d.split) (hZ : ∀ i, 0 ≤ α i Z) :
    d.rho (d.projection g) ≤ d.rho Z + d.rho (d.projection (g * R.exp (-(Z : R.lieAlgebra)))) := by
  let F (t : ℝ) :=
    t * d.rho Z + d.rho (d.projection (g * R.exp (t • (-(Z : R.lieAlgebra)))))
  have hF (t : ℝ) : ∃ v, 0 ≤ v ∧ HasDerivAt F v t := by
    obtain ⟨B, Y, k, hk⟩ :=
      d.exists_iwasawa_factors (g * R.exp (t • (-(Z : R.lieAlgebra))))
    have hp := d.hasDerivAt_rho_projection_mul_exp g (-Z) t hk
    have hl := d.iwasawaLogDerivative_adjoint_le_rho b α hpos hroot Z hZ k
    refine ⟨d.rho Z - d.iwasawaLogDerivative (R.adjoint (k : G) (Z : R.lieAlgebra)),
      sub_nonneg.mpr hl, ?_⟩
    have hs := ((hasDerivAt_id t).mul_const (d.rho Z)).add hp
    change HasDerivAt F (1 * d.rho Z +
      d.iwasawaLogDerivative (R.adjoint (k : G) (-(Z : R.lieAlgebra)))) t at hs
    simpa only [one_mul, map_neg, sub_eq_add_neg] using hs
  have hm : Monotone F := monotone_of_deriv_nonneg
    (fun t => (hF t).choose_spec.2.differentiableAt)
    (fun t => by rw [(hF t).choose_spec.2.deriv]; exact (hF t).choose_spec.1)
  simpa only [F, zero_mul, zero_smul, R.exp_zero, mul_one, zero_add, one_mul, one_smul]
    using hm (show (0 : ℝ) ≤ 1 from zero_le_one)

theorem normalizedSphericalXi_le_add {n : ℕ} (b : Module.Basis (Fin n) ℝ 𝔫)
    (α : Fin n → Module.Dual ℝ d.split)
    (hpos : ∀ i, 0 < α i d.direction)
    (hroot : ∀ i (X : d.split), ⁅(X : R.lieAlgebra), (b i : R.lieAlgebra)⁆ =
      α i X • (b i : R.lieAlgebra))
    (X Z : d.split) (hZ : ∀ i, 0 ≤ α i Z) :
    d.normalizedSphericalXi X ≤ d.normalizedSphericalXi (X + Z) := by
  let F (Y : d.split) (k : K) :=
    Real.exp (d.rho Y + d.rho (d.projection ((k : G) * R.exp (-(Y : R.lieAlgebra)))))
  have hF (Y : d.split) : Continuous (F Y) :=
    (continuous_const.add (d.rho.continuous_of_finiteDimensional.comp
      (d.continuous_projection.comp (continuous_subtype_val.mul_const _)))).rexp
  have he (Y : d.split) : d.normalizedSphericalXi Y = ∫ k, F Y k ∂dk := by
    rw [normalizedSphericalXi, sphericalXi_eq_integral_iwasawaWeight, ← integral_const_mul]
    simp only [F, iwasawaWeight, Real.exp_add]
  rw [he, he]
  refine integral_mono
    ((hF X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hF (X + Z)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  intro k
  apply Real.exp_le_exp.mpr
  have h := d.rho_projection_exp_neg_le b α hpos hroot
    ((k : G) * R.exp (-(X : R.lieAlgebra))) Z hZ
  have hexp : R.exp (-((X + Z : d.split) : R.lieAlgebra)) =
      R.exp (-(X : R.lieAlgebra)) * R.exp (-(Z : R.lieAlgebra)) := by
    change R.exp ((-(X + Z) : d.split) : R.lieAlgebra) = _
    rw [neg_add, d.exp_split_add]
    rfl
  simpa only [F, map_add, hexp, ← mul_assoc, add_assoc] using add_le_add (le_refl (d.rho X)) h

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
