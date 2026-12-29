import Langlands.Stabilization.Local.TwistedRows

/-! # Evaluating the regular row by any transfer decomposition -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted

private theorem transfer_value {U V W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (T : U →ₗ[ℂ] V) (S : U →ₗ[ℂ] W) (hk : LinearMap.ker T ≤ LinearMap.ker S) (d : U) :
    let r := (T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict).choose
    (S.comp r).exists_extend.choose (T d) = S d := by
  let r := (T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict).choose
  have hr : T (r (T.rangeRestrict d)) = T d := congrArg Subtype.val
    (LinearMap.congr_fun
      (T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict).choose_spec
      (T.rangeRestrict d))
  have hs : S (r (T.rangeRestrict d)) = S d := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hk (by rw [LinearMap.mem_ker, map_sub, hr, sub_self])
  exact (LinearMap.congr_fun (S.comp r).exists_extend.choose_spec (T.rangeRestrict d)).trans hs

theorem twistedRows : TwistedRowsStatement := by
  intro src rows F _ _ _ _ _ X M t L C H h compat p
  have hp : M.tests.eval p.val ∈ sourceGeom M :=
    ((src M X).1 L).1 (((src M X).1 L).2 p)
  have ht : LinearMap.range C.E.transfer = sourceGeom M := C.E.image
  refine ⟨show M.tests.eval p.val ∈ LinearMap.range C.E.transfer from ht.symm ▸ hp, ?_⟩
  intro d hd
  refine ⟨hp, fun f => ?_⟩
  have he : C.E.integral C.stable (M.tests.eval p.val) = C.E.weighted C.stable d := by
    rw [← hd]
    exact transfer_value C.E.transfer (C.E.weighted C.stable) C.descends d
  have hi := ((rows X).2 M L C.invariant).2 C.invariant.integral
  have hx := hi.mp (fun _ _ => rfl) ⟨M.tests.eval p.val, hp⟩ f
  change C.E.integral C.stable (M.tests.eval p.val) (X.tests.classOf f) -
    C.invariant.integral (M.tests.eval p.val) (X.tests.classOf f) = _
  dsimp only at hx
  rw [he, hx, compat p hp f, sub_sub_eq_add_sub, add_sub_right_comm]

end Langlands.Stabilization.Local.Twisted
