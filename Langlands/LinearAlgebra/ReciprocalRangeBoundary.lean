import Mathlib.LinearAlgebra.Isomorphisms

/-! # The boundary map from a quotient kernel -/

noncomputable section

set_option autoImplicit false

namespace Langlands.LinearAlgebra

universe uR uM uN uC uU

variable {R : Type uR} [DivisionRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {C : Type uC} [AddCommGroup C] [Module R C]
  {U : Type uU} [AddCommGroup U] [Module R U]
  (a : M →ₗ[R] N) (p : M →ₗ[R] U) (q : N →ₗ[R] C)
  (sM : Module.End R M) (sN : Module.End R N) (sC : Module.End R C)

/-- For the commuting squares given by `a` and a quotient `q` with kernel
`a.range`, a lift of `sN y` through `a` defines a boundary on `sC.ker`.
The two kernel inclusions make this map well defined and injective. -/
def ReciprocalRangeBoundaryStatement : Prop :=
  Function.Surjective q → q.ker = a.range → p.ker = sM.range →
  (∀ x, a (sM x) = sN (a x)) → (∀ y, q (sN y) = sC (q y)) →
  a.ker ≤ sM.range → sN.ker ≤ a.range →
    ∃ boundary : sC.ker →ₗ[R] U, Function.Injective boundary ∧
      ∀ x y, a x = sN y → ∀ hy : q y ∈ sC.ker, boundary ⟨q y, hy⟩ = p x

set_option maxHeartbeats 450000 in
theorem reciprocalRangeBoundary : ReciprocalRangeBoundaryStatement a p q sM sN sC := by
  intro hq hqa hp ha hqs hka hks
  let H := (a.comp (LinearMap.fst R M N) - sN.comp (LinearMap.snd R M N)).ker
  have hH (w : H) : a w.val.1 = sN w.val.2 := sub_eq_zero.mp w.property
  let f : H →ₗ[R] sC.ker := ((q.comp (LinearMap.snd R M N)).comp H.subtype).codRestrict sC.ker fun w => by
    change sC (q w.val.2) = 0
    rw [← hqs, ← hH]
    exact LinearMap.mem_ker.mp (hqa.symm ▸ a.mem_range_self w.val.1)
  let g : H →ₗ[R] U := (p.comp (LinearMap.fst R M N)).comp H.subtype
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨y, hy⟩ := hq z.val
    have hsy : sN y ∈ q.ker := by
      change q (sN y) = 0
      rw [hqs, hy]
      exact z.property
    obtain ⟨x, hx⟩ : sN y ∈ a.range := hqa ▸ hsy
    let w : H := ⟨(x, y), show a x - sN y = 0 by rw [hx, sub_self]⟩
    exact ⟨w, Subtype.ext hy⟩
  have hfg : f.ker ≤ g.ker := by
    intro w hw
    have hwq : w.val.2 ∈ q.ker := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
    obtain ⟨x, hx⟩ : w.val.2 ∈ a.range := hqa ▸ hwq
    have hzero : w.val.1 - sM x ∈ a.ker := by
      change a (w.val.1 - sM x) = 0
      rw [map_sub, ha, hx, hH, sub_self]
    have hp₁ : w.val.1 - sM x ∈ p.ker := hp.symm ▸ hka hzero
    have hp₂ : sM x ∈ p.ker := hp.symm ▸ sM.mem_range_self x
    change w.val.1 ∈ p.ker
    rw [← sub_add_cancel w.val.1 (sM x)]
    exact p.ker.add_mem hp₁ hp₂
  let e := f.quotKerEquivOfSurjective hf
  let boundary : sC.ker →ₗ[R] U := (f.ker.liftQ g hfg).comp e.symm.toLinearMap
  have hBoundary (w : H) : boundary (f w) = g w := by
    have he : e.symm (f w) = Submodule.Quotient.mk w := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (f.ker.liftQ g hfg) (e.symm (f w)) = _
    rw [he, Submodule.liftQ_apply]
  refine ⟨boundary, ?_, fun x y h hy => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨w, rfl⟩ := hf z
    rw [hBoundary] at hz
    have hpw : w.val.1 ∈ p.ker := hz
    obtain ⟨x, hx⟩ : w.val.1 ∈ sM.range := hp ▸ hpw
    have hzero : w.val.2 - a x ∈ sN.ker := by
      change sN (w.val.2 - a x) = 0
      rw [map_sub, ← ha, hx, hH, sub_self]
    have hy₁ : w.val.2 - a x ∈ q.ker := hqa.symm ▸ hks hzero
    have hy₂ : a x ∈ q.ker := hqa.symm ▸ a.mem_range_self x
    apply Subtype.ext
    change w.val.2 ∈ q.ker
    rw [← sub_add_cancel w.val.2 (a x)]
    exact q.ker.add_mem hy₁ hy₂
  · let w : H := ⟨(x, y), show a x - sN y = 0 by rw [h, sub_self]⟩
    exact hBoundary w

end Langlands.LinearAlgebra
