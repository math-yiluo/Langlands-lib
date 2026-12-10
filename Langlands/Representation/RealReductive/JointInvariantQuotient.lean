import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Irreducible quotients for a family of operators and Schur's lemma

In a nonzero finite-dimensional vector space with a family `S` of operators, a proper
`S`-invariant subspace `U` that is maximal among proper invariant subspaces exists; the family then
acts irreducibly on the quotient by `U`. Over `ℂ`, an operator preserving `U` and commuting with
every member of `S` acts on that quotient by a scalar (Schur's lemma).
-/

set_option autoImplicit false

namespace Langlands

/-- A family of operators on a nonzero finite-dimensional space has a proper invariant subspace
that is maximal among proper invariant subspaces. -/
theorem exists_maximal_invariant_submodule {K Q : Type*} [Field K] [AddCommGroup Q]
    [Module K Q] [FiniteDimensional K Q] [Nontrivial Q] (S : Set (Module.End K Q)) :
    ∃ U : Submodule K Q, U ≠ ⊤ ∧ (∀ T ∈ S, ∀ q ∈ U, T q ∈ U) ∧
      ∀ W : Submodule K Q, U ≤ W → (∀ T ∈ S, ∀ q ∈ W, T q ∈ W) → W = U ∨ W = ⊤ := by
  classical
  obtain ⟨U, ⟨hU, hUinv⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {W : Submodule K Q | W ≠ ⊤ ∧ ∀ T ∈ S, ∀ q ∈ W, T q ∈ W}
    ⟨⊥, bot_ne_top, fun T _ q hq => by
      rw [(Submodule.mem_bot K).mp hq, map_zero]
      exact Submodule.zero_mem _⟩
  refine ⟨U, hU, hUinv, fun W hUW hW => ?_⟩
  by_cases hWtop : W = ⊤
  · exact Or.inr hWtop
  · left
    by_contra hne
    exact hmax W ⟨hWtop, hW⟩ (lt_of_le_of_ne hUW (Ne.symm hne))

/-- **Schur's lemma modulo a maximal invariant subspace.** Let `U` be a proper subspace invariant
under a family `S` of operators of a finite-dimensional complex space and maximal among proper
invariant subspaces. An operator `T₀` preserving `U` and commuting with every member of `S` acts
on the quotient by `U` as a scalar `c`. -/
theorem exists_smul_sub_mem_of_maximal_invariant {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    [FiniteDimensional ℂ Q] (S : Set (Module.End ℂ Q)) (U : Submodule ℂ Q) (hU : U ≠ ⊤)
    (hUinv : ∀ T ∈ S, ∀ q ∈ U, T q ∈ U)
    (hmax : ∀ W : Submodule ℂ Q, U ≤ W → (∀ T ∈ S, ∀ q ∈ W, T q ∈ W) → W = U ∨ W = ⊤)
    (T₀ : Module.End ℂ Q) (hT₀ : ∀ q ∈ U, T₀ q ∈ U) (hcomm : ∀ T ∈ S, Commute T₀ T) :
    ∃ c : ℂ, ∀ q, T₀ q - c • q ∈ U := by
  classical
  have : Nontrivial (Q ⧸ U) := Submodule.Quotient.nontrivial_iff.mpr hU
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (U.mapQ U T₀ hT₀)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  obtain ⟨q₀, rfl⟩ := Submodule.Quotient.mk_surjective U v
  refine ⟨c, ?_⟩
  let W : Submodule ℂ Q :=
    { carrier := {q | T₀ q - c • q ∈ U}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_add, smul_add] at ha hb ⊢
        convert U.add_mem ha hb using 1
        abel
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
        rw [smul_comm c r a, ← smul_sub]
        exact U.smul_mem r ha }
  have hUW : U ≤ W := fun q hq => U.sub_mem (hT₀ q hq) (U.smul_mem c hq)
  have hWinv : ∀ T ∈ S, ∀ q ∈ W, T q ∈ W := by
    intro T hT q hq
    show T₀ (T q) - c • T q ∈ U
    have h : T₀ (T q) - c • T q = T (T₀ q - c • q) := by
      rw [map_sub, map_smul, ← Module.End.mul_apply, (hcomm T hT).eq, Module.End.mul_apply]
    rw [h]
    exact hUinv T hT _ hq
  rcases hmax W hUW hWinv with h | h
  · exfalso
    have hq₀W : q₀ ∈ W := by
      show T₀ q₀ - c • q₀ ∈ U
      have h1 := hv.apply_eq_smul
      rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h1
      exact h1
    rw [h] at hq₀W
    exact hv.2 ((Submodule.Quotient.mk_eq_zero U).mpr hq₀W)
  · intro q
    have hq : q ∈ W := h ▸ Submodule.mem_top
    exact hq

end Langlands
