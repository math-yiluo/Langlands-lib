import Langlands.Stabilization.Ordinary.Local.ProperLeviGerms

/-! # Uniformity and triangular comparison of proper Levi germs -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v x l w

namespace Langlands.Stabilization.Ordinary.Local

/-- Take finitely many tests spanning the image in the dual of `U`. -/
theorem Germs.uniformGermAnnihilation : Germs.UniformGermAnnihilation.{u,v,x} := by
  intro A U _ N X F d hd
  let P : N →ₗ[ℂ] Module.Dual ℂ U :=
    U.subtype.dualMap.comp ((Module.Dual.eval ℂ A.Q).comp N.subtype)
  let B := Module.finBasis ℂ (LinearMap.range P)
  choose f hf using fun j => (B j).property
  have hall : ∀ᶠ i in F, ∀ j, (d i).val (f j).val = 0 :=
    eventually_all.mpr fun j => hd _ (f j).property
  filter_upwards [hall] with i hi
  let e := (Module.Dual.eval ℂ U (d i)).comp (LinearMap.range P).subtype
  have he : e = 0 := by
    apply B.ext
    intro j
    change (B j).val (d i) = 0
    rw [← hf j]
    exact hi j
  refine (Submodule.mem_dualAnnihilator _).mpr fun q hq => ?_
  exact LinearMap.congr_fun he (P.rangeRestrict ⟨q, hq⟩)

/-- Induction over all proper ambient groups in the expansion. -/
theorem Germs.properLeviGermComparison : Germs.ProperLeviGermComparison.{u,v,x,l} := by
  intro X F L below rank hr A U _ g gE w wE hw h a
  induction a using (measure rank).wf.induction with
  | h a ih =>
    have hall : ∀ᶠ i in F, ∀ b ∈ below a, gE b i = g b i :=
      (eventually_all_finset _).mpr fun b hb => ih b (hr a b hb)
    have hdiff (f : (A a).Q) (_ : f ∈ (⊤ : Submodule ℂ (A a).Q)) :
        ∀ᶠ i in F, (gE a i - g a i).val f = 0 := by
      filter_upwards [hall, h a f] with i hi heq
      have hs : ∑ b ∈ below a, wE a b (gE b i) f = ∑ b ∈ below a, w a b (g b i) f := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hw a b hb, hi b hb]
      rw [hs] at heq
      exact sub_eq_zero.mpr (add_right_cancel heq)
    filter_upwards [Germs.uniformGermAnnihilation (A a) (U a) ⊤ X F
      (fun i => gE a i - g a i) hdiff] with i hi
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    exact sub_eq_zero.mp ((Submodule.mem_dualAnnihilator _).mp hi f Submodule.mem_top)

/-- Test the stable germ on the given subspace and kill the coordinates
outside the allowed span using their kernels. -/
theorem Germs.properLeviStableGermSupport : Germs.ProperLeviStableGermSupport.{u,v,x,l,w} := by
  classical
  intro A U J _ b N allowed hspan X F h K _ k s hs hsum
  have : FiniteDimensional ℂ U := Module.Finite.of_basis b
  have htop (f : A.Q) (hf : f ∈ N) : ∀ᶠ i in F, (h i).val f = 0 := by
    filter_upwards [hsum f hf] with i hi
    simpa only [hs f hf, mul_zero, Finset.sum_const_zero, add_zero] using hi
  filter_upwards [Germs.uniformGermAnnihilation A U N X F h htop] with i hi
  refine ⟨hi, fun j hj => ?_⟩
  have hk : Submodule.span ℂ (b '' allowed) ≤ LinearMap.ker (b.coord j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    have hne : r ≠ j := fun e => hj (e ▸ hr)
    change b.repr (b r) j = 0
    rw [Module.Basis.repr_self_apply, ite_eq_right hne]
  exact LinearMap.mem_ker.mp (hk (hspan _ hi))

/-- The uniformity argument applies to both comparisons. -/
theorem properLeviGerms : ProperLeviGermsStatement.{u,v,x,l,w} :=
  ⟨Germs.uniformGermAnnihilation, Germs.properLeviGermComparison,
    Germs.properLeviStableGermSupport⟩

end Langlands.Stabilization.Ordinary.Local
