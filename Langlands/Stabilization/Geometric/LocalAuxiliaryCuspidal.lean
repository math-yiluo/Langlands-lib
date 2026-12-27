import Langlands.Stabilization.Geometric.LocalAuxiliaryHeight
import Langlands.Stabilization.Geometric.LocalAlmostEpsilon

/-! # Cuspidality of stable auxiliary classes by restriction on each height slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}

/-- A stable regular evaluation is geometric by finiteness on its Jordan fibre. -/
theorem eval_mem_stableGeom (Q : StableFibres Y) (p : Y.tests.Index) :
    Y.tests.eval p ∈ stableGeom Y := by
  let c := (stableTests Y.s Q.Q).index p
  have hf : FiniteOrbits (rationalTwist Y.θ) (Q.Q.value ⁻¹' {c}) :=
    Q.jordan.finiteOrbits (Q.reps c) fun s h => by simp [h]
  apply stable_supported_le Y Q.Q hf
  rw [(stableTests Y.s Q.Q).supported_eq_sum (finite_singleton c), iSup_singleton]
  exact eval_mem_geometricAt (q := (stableTests Y.s Q.Q).index) p

variable [CharZero F] {B : Type} [AddCommGroup B] (H : AuxiliaryHeight Y B)
  (laws : DescentLaws.{0}) {K : Type*} {V : K → StableSpace F}
  (L : ∀ k, TargetLevi Y (V k))

/-- The intersection of the kernels of the given stable constant terms
    on every height slice. -/
def cuspidal : Submodule ℂ H.orbital :=
  ⨅ k, ⨅ b : B, LinearMap.ker (((L k).restrict laws).comp
    ((LinearMap.proj b).comp H.orbital.subtype))

theorem mem_cuspidal (u : H.orbital) : u ∈ H.cuspidal laws L ↔
    ∀ k b, (L k).restrict laws (u.val b) = 0 := by
  simp only [cuspidal, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.proj_apply]

theorem mem_cuspidal_iff_regular (u : H.orbital) : u ∈ H.cuspidal laws L ↔
    ∀ k (p : (L k).W.up.regular), H.eval ((L k).W.up.ambient p) u = 0 := by
  classical
  rw [H.mem_cuspidal laws L]
  constructor
  · intro h k p
    let q := (L k).W.up.ambient p
    let b := H.height (H.parameter.index q)
    have hv := (L k).eval laws p (u.val b)
    rw [h, map_zero] at hv
    exact hv.symm
  · intro h k b
    apply StableRestriction.eq_of_eval (L k).W (V k).s (V k).coherent (V k).central stableSeparation
    intro p
    rw [(L k).eval laws p, map_zero]
    exact (H.eval_slice u b ((L k).W.up.ambient p)).trans (by rw [h]; simp)

/-- The sum of slice evaluations by an induced regular distribution is
    supported at the single height of the corresponding ambient point. -/
theorem induced_regular_value (u : H.orbital) (k : K) (p : (L k).W.up.regular) :
    (∑ᶠ b, ((L k).restrict laws).dualMap ((V k).tests.eval p.val) (u.val b)) =
      H.eval ((L k).W.up.ambient p) u := by
  classical
  let q := (L k).W.up.ambient p
  let y := H.height (H.parameter.index q)
  have hv (b) : ((L k).restrict laws).dualMap ((V k).tests.eval p.val) (u.val b) =
      if y = b then H.eval q u else 0 :=
    ((L k).eval laws p _).trans (H.eval_slice u b q)
  refine (finsum_eq_single _ y ?_).trans ((hv y).trans (ite_eq_left rfl))
  intro b hb
  exact (hv b).trans (ite_eq_right (Ne.symm hb))

/-- Geometric induction detects exactly the same subspace as the stable
    constant terms. -/
theorem mem_cuspidal_iff_induced (Q : ∀ k, StableFibres (V k)) (u : H.orbital) :
    u ∈ H.cuspidal laws L ↔ ∀ k (δ : Dist (V k).tests), δ ∈ stableGeom (V k) →
      (∑ᶠ b, ((L k).restrict laws).dualMap δ (u.val b)) = 0 := by
  constructor
  · intro hu k δ _
    have hz := (H.mem_cuspidal laws L u).mp hu
    apply finsum_eq_zero_of_forall_eq_zero
    intro b
    change δ ((L k).restrict laws (u.val b)) = 0
    rw [hz, map_zero]
  · intro h
    apply (H.mem_cuspidal_iff_regular laws L u).mpr
    intro k p
    rw [← H.induced_regular_value laws L u k p]
    exact h k _ (eval_mem_stableGeom (Q k) p.val)

end Langlands.Stabilization.Geometric.AuxiliaryHeight
