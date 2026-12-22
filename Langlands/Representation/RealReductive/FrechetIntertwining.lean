import Langlands.Representation.RealReductive.SmoothVectorsLie
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.GlobalizationGroupLaw
import Mathlib.Analysis.Calculus.MeanValue

/-! # Equivariance from the infinitesimal action and the maximal compact -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive

open Filter
open scoped _root_.Topology

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)
  {π : FrechetRepresentation.{v,b} G} {τ : FrechetRepresentation.{v,c} G}

/-- On every vector, every one-parameter derivative exists in the source
and is carried to the corresponding derivative in the target. -/
def IntertwinesLieFrechet (T : π.Space →L[ℂ] τ.Space) : Prop :=
  ∀ (X : R.lieAlgebra) (v : π.Space), ∃ w : π.Space,
    HasLieDerivativeFrechet R π X v w ∧ HasLieDerivativeFrechet R τ X (T v) (T w)

namespace IntertwinesLieFrechet

variable {R} {T : π.Space →L[ℂ] τ.Space} (h : IntertwinesLieFrechet R T)
include h

private theorem tendsto_difference (X : R.lieAlgebra) (v : π.Space) :
    Tendsto (fun t : ℝ => t⁻¹ •
      (T (π.action (R.exp (t • X)) v) - τ.action (R.exp (t • X)) (T v)))
        (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨w, hv, hw⟩ := h X v
  have ht := ((T.continuous.tendsto w).comp hv).sub hw
  rw [sub_self] at ht
  refine ht.congr fun t => ?_
  simp only [Function.comp_apply, ContinuousLinearMap.map_smul_of_tower, map_sub,
    ← smul_sub, sub_sub_sub_cancel_right]

private theorem derivative_zero (X : R.lieAlgebra) (v : π.Space)
    (L : τ.Space →L[ℂ] ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => L (τ.action (R.exp (t • X))⁻¹ (T (π.action (R.exp (t • X)) v))))
      0 s := by
  let u := fun t : ℝ => R.exp (t • X)
  have hu : Continuous (fun t : ℝ => (u (s + t))⁻¹) :=
    (R.continuous_exp.comp ((continuous_const.add continuous_id).smul continuous_const)).inv
  have hu' : Tendsto (fun t : ℝ => (u (s + t))⁻¹) (𝓝[≠] 0) (𝓝 (u s)⁻¹) := by
    simpa only [add_zero] using (hu.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have ht := (show Continuous (fun p : G × τ.Space => τ.action p.1 p.2) from
    τ.continuous_action).tendsto ((u s)⁻¹, 0)
  have hd := ht.comp (hu'.prodMk_nhds (h.tendsto_difference X (π.action (u s) v)))
  simp only [map_zero] at hd
  have hl := (L.continuous.tendsto 0).comp hd
  rw [map_zero] at hl
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hl.congr fun t => ?_
  have he : u (s + t) = u t * u s := by
    unfold u
    rw [add_comm, R.exp_add_smul]
  change L (τ.action (u (s + t))⁻¹ (t⁻¹ •
    (T (π.action (u t) (π.action (u s) v)) - τ.action (u t) (T (π.action (u s) v))))) =
    t⁻¹ • (L (τ.action (u (s + t))⁻¹ (T (π.action (u (s + t)) v))) -
      L (τ.action (u s)⁻¹ (T (π.action (u s) v))))
  simp only [ContinuousLinearMap.map_smul_of_tower, map_sub, he, mul_inv_rev, map_mul,
    mul_apply_eq_comp, τ.action_inv_apply_action]

/-- The translated comparison is constant along each one-parameter subgroup. -/
theorem exp (X : R.lieAlgebra) (v : π.Space) :
    T (π.action (R.exp X) v) = τ.action (R.exp X) (T v) := by
  have he : τ.action (R.exp X)⁻¹ (T (π.action (R.exp X) v)) = T v := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have hd := h.derivative_zero X v L
    have ht := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) 1 0
    simpa only [one_smul, zero_smul, R.exp_zero, inv_one, map_one, one_apply_eq_self] using ht
  have ht := congrArg (τ.action (R.exp X)) he
  change (τ.action (R.exp X) * τ.action (R.exp X)⁻¹) _ = _ at ht
  rwa [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at ht

/-- The compact action accounts for every component in the Cartan decomposition. -/
theorem equivariant (hk : ∀ (k : R.maximalCompact) (v : π.Space),
    T (π.action k v) = τ.action k (T v)) (g : G) (v : π.Space) :
    T (π.action g v) = τ.action g (T v) := by
  rw [← GlobalizationGroupLaw.exp_polarPart_mul R g, map_mul, map_mul,
    mul_apply_eq_comp, mul_apply_eq_comp, h.exp, hk]

end IntertwinesLieFrechet
end Langlands.RealReductive
