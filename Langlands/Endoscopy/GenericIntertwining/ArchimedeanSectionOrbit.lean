import Langlands.Representation.RealReductive.SmoothVectorsLie
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Smooth Hilbert orbits in exponential coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Filter Set _root_.Topology
open scoped ContDiff Manifold

private theorem hasFDerivAt_of_scalar_derivatives
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {f : V → H} {D : V → V →L[ℝ] H}
    {a : V} (hc : ContinuousAt D a)
    (hd : ∀ (ℓ : StrongDual ℂ H) (x : V),
      HasFDerivAt (fun y => ℓ (f y)) ((ℓ.restrictScalars ℝ).comp (D x)) x) :
    HasFDerivAt f (D a) a := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc.eventually (Metric.ball_mem_nhds (D a) hε))
  filter_upwards [Metric.ball_mem_nhds a hr] with y hy
  obtain ⟨ℓ, hℓ, he⟩ := exists_dual_vector'' ℂ (f y - f a - D a (y - a))
  let L := ℓ.restrictScalars ℝ
  have hb (x : V) (hx : x ∈ Metric.ball a r) : ‖L.comp (D x) - L.comp (D a)‖ ≤ ε := by
    rw [← ContinuousLinearMap.comp_sub]
    refine (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_)
    · simpa [L] using hℓ
    · simpa only [dist_eq_norm] using (hball x hx).le
  have h := (convex_ball a r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x _ => (hd ℓ x).hasFDerivWithinAt) hb (Metric.mem_ball_self hr) hy
  have hn := congrArg norm he
  rw [map_sub, map_sub, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hn
  exact hn.ge.trans h

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v,b} G}

local notation "𝔤" => R.lieAlgebra

/-- Smoothness of the orbit of a smooth Hilbert vector, in the Hilbert norm. -/
theorem contDiffAt_hilbertOrbit_exp {v : π.Space} (hv : v ∈ smoothVectorsFrechet R π.toFrechet)
    (g : G) : ContDiffAt ℝ ∞ (fun X : 𝔤 => π.action (g * R.exp X) v) 0 := by
  let F (w : List 𝔤) (X : 𝔤) : π.Space :=
    π.action (g * R.exp X) (iteratedLieDerivativeFrechet R π.toFrechet w v)
  let D (w : List 𝔤) (X : 𝔤) : 𝔤 →L[ℝ] π.Space :=
    (∑ j, (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ 𝔤).coord j)).smulRight
      (F (Module.finBasis ℝ 𝔤 j :: w) X)).comp (fderiv ℝ (R.expTransition X) X)
  have hd (w : List 𝔤) (ℓ : StrongDual ℂ π.Space) (X : 𝔤) :
      HasFDerivAt (fun Y => ℓ (F w Y)) ((ℓ.restrictScalars ℝ).comp (D w X)) X := by
    have h := R.hasFDerivAt_mul_exp (orbitCoefficientFrechet R π.toFrechet ℓ v)
      (fun Y w => Y :: w) (continuous_orbitCoefficientFrechet hv ℓ)
      (hasDerivAt_orbitCoefficientFrechet hv ℓ) w g X
    refine h.congr_fderiv (ContinuousLinearMap.ext fun Y => ?_)
    simp only [RealReductiveGroup.expDerivative, D, ContinuousLinearMap.comp_apply,
      sum_apply, map_sum, ContinuousLinearMap.smulRight_apply,
      map_smul, ContinuousLinearMap.coe_restrictScalars']
    rfl
  have hF : ∀ n : ℕ, ∀ w, ContDiffAt ℝ n (F w) 0 := by
    intro n
    induction n with
    | zero =>
      intro w
      have hc := ((mem_smoothVectorsFrechet_iff R π.toFrechet v).mp hv w).2
      have h : Continuous (F w) := hc.comp (continuous_const.mul R.continuous_exp)
      exact (contDiff_zero.mpr h).contDiffAt
    | succ n ih =>
      intro w
      have hD : ContDiffAt ℝ n (D w) 0 := by
        refine ContDiffAt.clm_comp ?_ (R.contDiffAt_fderiv_expTransition n)
        exact ContDiffAt.sum fun j _ => contDiffAt_const.smulRight (ih _)
      rw [Nat.cast_succ]
      refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨D w, ?_, hD⟩
      refine ⟨_, hD.eventually (by simp), fun x hx => ?_⟩
      change ContDiffAt ℝ n (D w) x at hx
      exact hasFDerivAt_of_scalar_derivatives hx.continuousAt (hd w)
  exact contDiffAt_infty.mpr fun n => hF n []

end Langlands.RealReductive
