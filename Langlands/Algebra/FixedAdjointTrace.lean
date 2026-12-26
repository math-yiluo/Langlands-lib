import Langlands.Algebra.ReductiveCenterProjection
import Langlands.LocalFactor.BrauerKernel.Trace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! # Adjoint trace on fixed Lie subalgebras -/

noncomputable section

open LieAlgebra

namespace Langlands.Algebra.FixedTrace

variable {k V W : Type*} [Field k] [CharZero k]

section Linear

variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

private theorem trace_zero (B : LinearMap.BilinForm k V) (hB : B.Nondegenerate)
    (T : V →ₗ[k] V) (h : ∀ u v, B (T u) v = - B u (T v)) :
    LinearMap.trace k V T = 0 := by
  let e := B.toDual hB
  have he : e.conj T = -(Module.Dual.transpose (R := k) T) := by
    ext φ v
    change B (T (e.symm φ)) v = - φ (T v)
    rw [h]
    exact congrArg (fun p : Module.Dual k V => -p (T v)) (e.apply_symm_apply φ)
  have ht := congrArg (LinearMap.trace k (Module.Dual k V)) he
  rw [LinearMap.trace_conj'] at ht
  have ht' := ht.trans (map_neg (LinearMap.trace k (Module.Dual k V))
    (Module.Dual.transpose (R := k) T))
  rw [LinearMap.trace_transpose'] at ht'
  exact (mul_eq_zero.mp (show (2 : k) * LinearMap.trace k V T = 0 by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact ht')).resolve_left two_ne_zero

/-- A skew endomorphism has trace zero on the quotient by the common radical. -/
private theorem trace_quotient (B : LinearMap.BilinForm k V) (hb : B.ker ≤ B.flip.ker)
    (T : V →ₗ[k] V) (h : ∀ u v, B (T u) v = - B u (T v)) (hp : B.ker ≤ B.ker.comap T) :
    LinearMap.trace k (V ⧸ B.ker) (B.ker.mapQ B.ker T hp) = 0 := by
  let β : LinearMap.BilinForm k (V ⧸ B.ker) := LinearMap.liftQ₂ B.ker B.ker B le_rfl hb
  have hn : β.Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro y hy
    obtain ⟨v,rfl⟩ := B.ker.mkQ_surjective y
    apply (Submodule.Quotient.mk_eq_zero B.ker).mpr
    rw [LinearMap.mem_ker]
    ext z
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) (B.ker.mkQ z)
  apply trace_zero β hn
  intro u v
  obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective u
  obtain ⟨y,rfl⟩ := B.ker.mkQ_surjective v
  exact h x y

/-- Suppose `i` identifies `W` with an invariant subspace inside the common radical
and `T` maps the radical into it. Then the trace on `W` equals the ambient trace. -/
theorem trace_subspace (B : LinearMap.BilinForm k V) (hb : B.ker ≤ B.flip.ker)
    (T : V →ₗ[k] V) (h : ∀ u v, B (T u) v = - B u (T v))
    (i : W →ₗ[k] V) (hi : Function.Injective i) (hW : LinearMap.range i ≤ B.ker)
    (hT : ∀ u ∈ B.ker, T u ∈ LinearMap.range i)
    (S : W →ₗ[k] W) (hs : ∀ w, i (S w) = T (i w)) :
    LinearMap.trace k W S = LinearMap.trace k V T := by
  have hp : B.ker ≤ B.ker.comap T := fun u hu => hW (hT u hu)
  rw [LocalFactor.BrauerKernel.trace_eq_trace_restrict_add_trace_mapQ B.ker T hp,
    trace_quotient B hb T h hp, add_zero]
  let j := i.codRestrict B.ker (fun w => hW ⟨w,rfl⟩)
  let r := (T.comp B.ker.subtype).codRestrict (LinearMap.range i) (fun u => hT u u.property)
  let p := (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp r
  have he (u : B.ker) : i (p u) = T u :=
    congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply (r u))
  have e1 : S = p.comp j := LinearMap.ext fun w => hi ((hs w).trans (he (j w)).symm)
  have e2 : T.restrict hp = j.comp p := LinearMap.ext fun u => Subtype.ext (he u).symm
  rw [e1, e2, LinearMap.trace_comp_comm']

end Linear

section Lie

variable [LieRing V] [LieAlgebra k V] [FiniteDimensional k V] [HasCentralRadical k V]
  [LieRing W] [LieAlgebra k W] [FiniteDimensional k W]

/-- The adjoint trace on the fixed Lie algebra of an arbitrary automorphism is the
ambient adjoint trace when the ambient Lie algebra has central radical. -/
theorem trace_fixed (e : V ≃ₗ⁅k⁆ V) (i : W →ₗ⁅k⁆ V) (hi : Function.Injective i)
    (hfix : ∀ v, v ∈ LinearMap.range i.toLinearMap ↔ e v = v) (w : W) :
    LinearMap.trace k W (ad k W w) = LinearMap.trace k V (ad k V (i w)) := by
  let K := killingForm k V
  let B : LinearMap.BilinForm k V := LinearMap.comp K (e.toLinearMap - 1)
  have hb : B.ker ≤ B.flip.ker := by
    intro u hu
    have hu' (x : V) : K (e u) x = K u x := by
      have h0 : K (e u - u) x = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hu) x
      rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    rw [LinearMap.mem_ker]
    ext v
    change K (e v - v) u = 0
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, LieModule.traceForm_comm k V V (e v),
      ← hu', killingForm_of_equiv_apply, LieModule.traceForm_comm]
  have he : e (i w) = i w := (hfix _).mp ⟨w,rfl⟩
  refine trace_subspace B hb (ad k V (i w)) ?_ i.toLinearMap hi ?_ ?_ (ad k W w)
    (fun z => i.map_lie w z)
  · intro u v
    change K (e ⁅i w, u⁆ - ⁅i w, u⁆) v = -K (e u - u) ⁅i w, v⁆
    rw [e.map_lie, he, ← lie_sub]
    exact LieModule.traceForm_apply_lie_apply' k V V _ _ _
  · intro v hv
    rw [LinearMap.mem_ker]
    change K (e v - v) = 0
    rw [(hfix v).mp hv, sub_self, map_zero]
  · intro u hu
    have hz : e u - u ∈ center k V := by
      change e u - u ∈ (center k V : Submodule k V)
      rw [← killingOrthogonal_top_eq_center]
      intro y _
      rw [LieModule.traceForm_comm]
      exact DFunLike.congr_fun (LinearMap.mem_ker.mp hu) y
    rw [hfix, ad_apply, e.map_lie, he, ← sub_eq_zero, ← lie_sub]
    exact hz (i w)

end Lie

end Langlands.Algebra.FixedTrace
