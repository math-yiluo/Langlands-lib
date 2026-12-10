import Langlands.Analysis.SymmetricCompactAverageLimit
import Langlands.Representation.RealReductive.SphericalXiInversion

/-! # A translation modulus for the logarithm of the spherical function -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates

open Langlands.Analysis Langlands.LinearLieGroup

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (d : R.IwasawaCoordinates)

local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

/-- The largest absolute Iwasawa log weight on the left compact translates. -/
def iwasawaLogModulus (g : G) : ℝ :=
  ⨆ k : K, |d.rho (d.projection ((k : G) * g))|

private theorem continuous_rho_projection : Continuous (fun g : G => d.rho (d.projection g)) :=
  d.rho.continuous_of_finiteDimensional.comp d.continuous_projection

private theorem abs_rho_projection_le_modulus (g : G) (k : K) :
    |d.rho (d.projection ((k : G) * g))| ≤ d.iwasawaLogModulus g :=
  le_ciSup (isCompact_range ((d.continuous_rho_projection.comp
    (continuous_subtype_val.mul_const g)).abs)).bddAbove k

theorem tendsto_iwasawaLogModulus : Tendsto d.iwasawaLogModulus (𝓝 1) (𝓝 0) := by
  have hc : Continuous (fun p : G × K => |d.rho (d.projection ((p.2 : G) * p.1))|) :=
    (d.continuous_rho_projection.comp ((continuous_subtype_val.comp continuous_snd).mul
      continuous_fst)).abs
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ g : G in 𝓝 1, ∀ k : K, |d.rho (d.projection ((k : G) * g))| < ε / 2 := by
    have h := (isCompact_univ (X := K)).eventually_forall_of_forall_eventually
      (P := fun g k => |d.rho (d.projection ((k : G) * g))| < ε / 2)
      (x₀ := (1 : G)) (fun k _ => by
        have hval : |d.rho (d.projection ((k : G) * (1 : G)))| < ε / 2 := by
          simpa only [mul_one, d.projection_coe_compact, map_zero, abs_zero] using half_pos hε
        exact (hc.continuousAt (x := ((1 : G), k))).tendsto (gt_mem_nhds hval))
    simpa only [mem_univ, forall_const] using h
  filter_upwards [hsmall] with g hg
  have hn : 0 ≤ d.iwasawaLogModulus g :=
    (abs_nonneg _).trans (d.abs_rho_projection_le_modulus g 1)
  have hu : d.iwasawaLogModulus g ≤ ε / 2 := ciSup_le fun k => (hg k).le
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hn] using hu.trans_lt (half_lt_self hε)

theorem abs_log_sphericalXi_mul_sub_le (x g : G) :
    |Real.log (sphericalXi d (x * g)) - Real.log (sphericalXi d x)| ≤ d.iwasawaLogModulus g := by
  let w (k : K) := d.iwasawaWeight ((k : G) * x)
  let f (k : K) := d.rho (d.projection ((k : G) * (x * g))) -
    d.rho (d.projection ((k : G) * x))
  have hw : Continuous w := d.continuous_iwasawaWeight.comp (continuous_subtype_val.mul_const x)
  have hf : Continuous f := (d.continuous_rho_projection.comp
    (continuous_subtype_val.mul_const (x * g))).sub
      (d.continuous_rho_projection.comp (continuous_subtype_val.mul_const x))
  have hf_bound (k : K) : |f k - 0| ≤ d.iwasawaLogModulus g := by
    obtain ⟨A, Y, l, h⟩ := d.exists_iwasawa_factors ((k : G) * x)
    have ha := d.projection_factors A Y l
    have hg : d.projection ((k : G) * (x * g)) = A + d.projection ((l : G) * g) := by
      rw [← mul_assoc, h]
      simp only [mul_assoc, d.projection_exp_split_mul, d.projection_exp_nilpotent_mul]
    simpa only [f, sub_zero, hg, h, ha, map_add, add_sub_cancel_left] using
      d.abs_rho_projection_le_modulus g l
  have hbound := abs_logIntegralExp_sub_le dk hw (fun _ => Real.exp_pos _) hf
    continuous_const hf_bound
  have hf_int : logIntegralExp dk w f = Real.log (sphericalXi d (x * g)) := by
    rw [logIntegralExp, sphericalXi_eq_integral_iwasawaWeight]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with k
    simp only [w, f, iwasawaWeight, ← Real.exp_add]
    congr 1
    ring
  have h0_int : logIntegralExp dk w (fun _ => 0) = Real.log (sphericalXi d x) := by
    simp only [logIntegralExp, Real.exp_zero, mul_one, sphericalXi_eq_integral_iwasawaWeight, w]
  rwa [hf_int, h0_int] at hbound

theorem abs_log_sphericalXi_mul_left_sub_le (hR : R.IsInnerType) (g x : G) :
    |Real.log (sphericalXi d (g * x)) - Real.log (sphericalXi d x)| ≤
      d.iwasawaLogModulus g⁻¹ := by
  have h := d.abs_log_sphericalXi_mul_sub_le x⁻¹ g⁻¹
  rw [← mul_inv_rev, R.sphericalXi_inversion hR d (g * x), R.sphericalXi_inversion hR d x] at h
  exact h

end Langlands.RealReductive.RealReductiveGroup.IwasawaCoordinates
