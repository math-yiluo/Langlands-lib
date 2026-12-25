import Langlands.Stabilization.Ordinary.Local.ShalikaCoordinates

/-! # Interpolation and uniqueness for the two Shalika expansions -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v w

namespace Langlands.Stabilization.Ordinary.Local

variable {A : Tests.{u,v}} {F : Filter A.Index} {J : Type w} [Fintype J]

/-- Every tuple of values on the chosen local distributions is attained by a test. -/
theorem exists_shalika_test (b : Module.Basis J ℂ (geometricAt A F)) (c : J → ℂ) :
    ∃ x : A.Test, ∀ j, (b j).val (A.classOf x) = c j := by
  let K := vanishing A F
  have : Module.Finite ℂ (A.Q ⧸ K) :=
    Submodule.finite_dualAnnihilator_iff.mp (Module.Finite.of_basis b)
  let e := K.dualQuotEquivDualAnnihilator
  let t : Module.Dual ℂ (Module.Dual ℂ (A.Q ⧸ K)) :=
    (b.constr ℂ c).comp e.toLinearMap
  obtain ⟨y, hy⟩ := (Module.evalEquiv ℂ (A.Q ⧸ K)).surjective t
  obtain ⟨f, rfl⟩ := K.mkQ_surjective y
  obtain ⟨x, rfl⟩ := A.kernel.mkQ_surjective f
  refine ⟨x, fun j => ?_⟩
  have hv := LinearMap.congr_fun hy (e.symm (b j))
  change e.symm (b j) (Submodule.Quotient.mk (A.classOf x)) =
    b.constr ℂ c (e (e.symm (b j))) at hv
  calc
    _ = e.symm (b j) (Submodule.Quotient.mk (A.classOf x)) :=
      (K.dualQuotEquivDualAnnihilator_symm_apply_mk (b j) _).symm
    _ = b.constr ℂ c (e (e.symm (b j))) := hv
    _ = b.constr ℂ c (b j) := congrArg (b.constr ℂ c) (e.apply_symm_apply (b j))
    _ = c j := b.constr_basis ℂ c j

/-- Expand the germ itself in the local basis before evaluating it on the test. -/
theorem shalika_expansion (b : Module.Basis J ℂ (geometricAt A F))
    {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A F g) (f : A.Q) :
    ∀ᶠ i in F, A.eval i f = ∑ j, shalikaCoord b hg i j * (b j).val f := by
  filter_upwards [hg.2 f] with i hi
  let v : geometricAt A F := ⟨g (A.eval i), hg.1 ⟨A.eval i, rfl⟩⟩
  let e := (Module.Dual.eval ℂ A.Q f).comp (geometricAt A F).subtype
  have h := congrArg e (b.sum_repr v)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  exact hi.symm.trans h.symm

/-- The test and its interpolant differ by an element of the local kernel
as soon as their regular evaluations agree on the detecting set. -/
theorem shalikaCoordinates : ShalikaCoordinatesStatement.{u,v,w} := by
  intro A F J _ b
  let p : A.Test →ₗ[ℂ] J → ℂ := LinearMap.pi fun j => (b j).val.comp A.classOf
  have hp : Function.Surjective p := by
    intro c
    obtain ⟨x, hx⟩ := exists_shalika_test b c
    exact ⟨x, funext hx⟩
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs' (c : J → ℂ) (j : J) : (b j).val (A.classOf (s c)) = c j :=
    congrFun (LinearMap.congr_fun hs c) j
  refine ⟨⟨s, hs'⟩, ?_⟩
  intro V hV g hg c f
  constructor
  · intro h j
    have hm : f - A.classOf (s c) ∈ vanishing A F := by
      apply hV
      filter_upwards [h, shalika_expansion b hg (A.classOf (s c))] with i hi hx hiV
      rw [map_sub, hi hiV, hx]
      simp only [hs', sub_self]
    have hz := (Submodule.mem_dualAnnihilator _).mp (b j).property _ hm
    rw [map_sub, hs'] at hz
    exact sub_eq_zero.mp hz
  · intro h
    filter_upwards [shalika_expansion b hg f] with i hi _
    simpa only [h] using hi

end Langlands.Stabilization.Ordinary.Local
