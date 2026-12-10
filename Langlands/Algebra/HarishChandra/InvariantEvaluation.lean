import Langlands.Algebra.HarishChandra.InvariantEvaluationStatement
import Mathlib.Algebra.Module.Submodule.Union

/-! # Finite orbits and evaluation of invariant polynomials -/

noncomputable section

namespace Langlands.Algebra

open Module

variable {k V W : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V]
  [IsReflexive k V] [Group W] [Finite W]

/-- Invariant polynomials distinguish the orbits of a finite group acting
linearly on the dual of a reflexive vector space over an infinite field. -/
theorem invariant_evaluation_eq_iff (action : W →* (Dual k V ≃ₗ[k] Dual k V))
    (x y : Dual k V) :
    (∀ q : SymmetricAlgebra k V,
      (∀ (s : W) (ξ : Dual k V), SymmetricAlgebra.lift (action s ξ) q =
        SymmetricAlgebra.lift ξ q) →
      SymmetricAlgebra.lift x q = SymmetricAlgebra.lift y q) ↔
      ∃ s : W, action s x = y := by
  constructor
  · intro hequal
    by_contra horbit
    classical
    let := Fintype.ofFinite W
    let p : W → Submodule k V := fun s => LinearMap.ker (action s y - x)
    have hp (s : W) : p s ≠ ⊤ := by
      intro hs
      have he : action s y = x := sub_eq_zero.mp (LinearMap.ker_eq_top.mp hs)
      apply horbit
      refine ⟨s⁻¹, ?_⟩
      rw [← he, ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    have hcard : (Finset.univ : Finset W).card < ENat.card k := by
      rw [ENat.card_eq_top_of_infinite]
      exact ENat.natCast_lt_top _
    have hproper := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp hcard
    obtain ⟨h, hh⟩ := (Set.ne_univ_iff_exists_notMem _).mp (Set.ssubset_univ_iff.mp hproper)
    have hne (s : W) : action s y h - x h ≠ 0 := by
      intro hz
      exact hh (Set.mem_iUnion₂.mpr ⟨s, Finset.mem_univ _, LinearMap.mem_ker.mpr hz⟩)
    let hₛ (s : W) : V :=
      (evalEquiv k V).symm ((Dual.eval k V h).comp (action s).toLinearMap)
    let q : SymmetricAlgebra k V :=
      ∏ s : W, (SymmetricAlgebra.ι k V (hₛ s) - algebraMap k _ (x h))
    have heval (ξ : Dual k V) :
        SymmetricAlgebra.lift ξ q = ∏ s : W, (action s ξ h - x h) := by
      simp only [q, hₛ, map_prod, map_sub, SymmetricAlgebra.lift_ι_apply, AlgHom.commutes,
        apply_evalEquiv_symm_apply, LinearMap.comp_apply, Dual.eval_apply, LinearEquiv.coe_coe]
      rfl
    have hfixed (t : W) (z : Dual k V) :
        SymmetricAlgebra.lift (action t z) q = SymmetricAlgebra.lift z q := by
      rw [heval, heval]
      refine Fintype.prod_equiv (Equiv.mulRight t) _ _ fun s => ?_
      change action s (action t z) h - x h = action (s * t) z h - x h
      rw [map_mul, LinearEquiv.mul_apply]
    have hzero : SymmetricAlgebra.lift x q = 0 := by
      rw [heval]
      apply Finset.prod_eq_zero (Finset.mem_univ (1 : W))
      rw [map_one]
      exact sub_self _
    have hnonzero : SymmetricAlgebra.lift y q ≠ 0 := by
      rw [heval, Finset.prod_ne_zero_iff]
      exact fun s _ => hne s
    exact hnonzero ((hequal q hfixed).symm.trans hzero)
  · rintro ⟨s, rfl⟩ q hq
    exact (hq s x).symm

/-- Invariant evaluations agree exactly on finite-group orbits. -/
theorem invariantEvaluation : InvariantEvaluationStatement := by
  intro k _ _ V _ _ _ W _ _ action x y
  exact invariant_evaluation_eq_iff action x y

end Langlands.Algebra
