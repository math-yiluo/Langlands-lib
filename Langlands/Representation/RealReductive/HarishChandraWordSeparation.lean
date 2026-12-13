import Langlands.Representation.RealReductive.HarishChandraTranslationPrimary
import Langlands.Representation.Archimedean.GKModuleDensity

/-! # Detecting the simple factors of a Harish-Chandra module by finite-dimensional tests -/

noncomputable section

open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

local notation "Words" => FreeAlgebra ℂ (R.maximalCompact ⊕ R.complexLieAlgebra)

/-- Evaluate a polynomial in the joint compact and Lie operators. -/
def wordAction (X : GKModule.{u,v,w} R) : Words →ₐ[ℂ] Module.End ℂ X.Space :=
  FreeAlgebra.lift ℂ (GKModuleDensity.gens X.compactAction X.lieAction)

variable {X : GKModule.{u,v,w} R} {S : GKModule.{u,v,w'} R}

@[simp] theorem wordAction_compact (k : R.maximalCompact) :
    X.wordAction (FreeAlgebra.ι ℂ (.inl k)) = X.compactAction k :=
  FreeAlgebra.lift_ι_apply _ _

@[simp] theorem wordAction_lie (z : R.complexLieAlgebra) :
    X.wordAction (FreeAlgebra.ι ℂ (.inr z)) = X.lieAction z :=
  FreeAlgebra.lift_ι_apply _ _

theorem intertwine_wordAction {f : X.Space →ₗ[ℂ] S.Space} (hf : X.IsIntertwiner S f)
    (a : Words) (x : X.Space) : f (X.wordAction a x) = S.wordAction a (f x) := by
  induction a using FreeAlgebra.induction generalizing x with
  | grade0 z => simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | grade1 i =>
    cases i with
    | inl k => simpa only [wordAction_compact] using hf.1 k x
    | inr z => simpa only [wordAction_lie] using hf.2 z x
  | mul a b ha hb => rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

private def wordOrbit (X : GKModule.{u,v,w} R) (x : X.Space) : Words →ₗ[ℂ] X.Space :=
  (LinearMap.applyₗ x).comp X.wordAction.toLinearMap

private theorem wordOrbit_surjective (hX : X.IsIrreducible) {x : X.Space} (hx : x ≠ 0) :
    Function.Surjective (wordOrbit X x) := by
  have hm (a : Words) (y : X.Space) (hy : y ∈ LinearMap.range (wordOrbit X x)) :
      X.wordAction a y ∈ LinearMap.range (wordOrbit X x) := by
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, show X.wordAction (a * b) x = _ by rw [map_mul]; rfl⟩
  apply LinearMap.range_eq_top.mp
  refine (hX.2 _ (fun k y hy => ?_) (fun z y hy => ?_)).resolve_left ?_
  · simpa only [wordAction_compact] using hm (FreeAlgebra.ι ℂ (.inl k)) y hy
  · simpa only [wordAction_lie] using hm (FreeAlgebra.ι ℂ (.inr z)) y hy
  · intro h
    have hx' : x ∈ LinearMap.range (wordOrbit X x) :=
      ⟨1, show X.wordAction 1 x = x by rw [map_one]; rfl⟩
    exact hx (by simpa [h] using hx')

private theorem separate_one (hX : X.IsIrreducible) (hS : S.IsIrreducible)
    (hne : ¬ X.IsEquivalent S) {x : X.Space} (hx : x ≠ 0) (s : S.Space) :
    ∃ a : Words, X.wordAction a x = x ∧ S.wordAction a s = 0 := by
  by_cases hs : s = 0
  · exact ⟨1, by simp, by simp [hs]⟩
  have he : ∃ a : Words, S.wordAction a s = 0 ∧ X.wordAction a x ≠ 0 := by
    by_contra! h
    have hk : LinearMap.ker (wordOrbit S s) ≤ LinearMap.ker (wordOrbit X x) :=
      fun a ha => LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))
    have hp := wordOrbit_surjective hS hs
    let f := (wordOrbit S s).liftOfSurjective hp ⟨wordOrbit X x, hk⟩
    have hf (a : Words) : f (S.wordAction a s) = X.wordAction a x :=
      LinearMap.equivOfSurjective_apply hp hk
    have hw (a : Words) (v : S.Space) : f (S.wordAction a v) = X.wordAction a (f v) := by
      obtain ⟨b,hb⟩ := hp v
      change S.wordAction b s = v at hb
      rw [← hb, hf, ← Module.End.mul_apply, ← map_mul, hf, map_mul, Module.End.mul_apply]
    have hi : Function.Injective f := by
      have hm (a : Words) (v : S.Space) (hv : v ∈ LinearMap.ker f) :
          S.wordAction a v ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker, hw, LinearMap.mem_ker.mp hv, map_zero]
      apply LinearMap.ker_eq_bot.mp
      refine (hS.2 _ (fun k y hy => ?_) (fun z y hy => ?_)).resolve_right ?_
      · simpa only [wordAction_compact] using hm (FreeAlgebra.ι ℂ (.inl k)) y hy
      · simpa only [wordAction_lie] using hm (FreeAlgebra.ι ℂ (.inr z)) y hy
      · intro htop
        have hv : S.wordAction 1 s ∈ LinearMap.ker f := by rw [htop]; exact Submodule.mem_top
        rw [LinearMap.mem_ker, hf, map_one] at hv
        exact hx hv
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨a, rfl⟩ := wordOrbit_surjective hX hx y
      exact ⟨_, hf a⟩
    apply hne
    refine IsEquivalent.symm ⟨LinearEquiv.ofBijective f ⟨hi, hsurj⟩, ?_, ?_⟩
    · intro k y
      change f (S.compactAction k y) = X.compactAction k (f y)
      simpa only [wordAction_compact] using hw (FreeAlgebra.ι ℂ (.inl k)) y
    · intro z y
      change f (S.lieAction z y) = X.lieAction z (f y)
      simpa only [wordAction_lie] using hw (FreeAlgebra.ι ℂ (.inr z)) y
  obtain ⟨a,ha,ha'⟩ := he
  obtain ⟨b,hb⟩ := wordOrbit_surjective hX ha' x
  exact ⟨b*a, by rw [map_mul]; exact hb, by rw [map_mul, Module.End.mul_apply, ha, map_zero]⟩

/-- A polynomial fixing one vector of a simple module and annihilating any given
finite-dimensional subspace of an inequivalent simple module. -/
theorem exists_wordAction_fix_and_kill (hX : X.IsIrreducible) (hS : S.IsIrreducible)
    (hne : ¬ X.IsEquivalent S) {x : X.Space} (hx : x ≠ 0)
    (W : Submodule ℂ S.Space) [FiniteDimensional ℂ W] :
    ∃ a : Words, X.wordAction a x = x ∧ ∀ s ∈ W, S.wordAction a s = 0 := by
  classical
  obtain ⟨t, ht⟩ := (Module.Finite.iff_fg.mp inferInstance : W.FG)
  have h (u : Finset S.Space) : ∃ a : Words, X.wordAction a x = x ∧ ∀ s ∈ u, S.wordAction a s = 0 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | @insert s u _ ih =>
      obtain ⟨a,ha,ha'⟩ := ih
      obtain ⟨b,hb,hb'⟩ := separate_one hX hS hne hx (S.wordAction a s)
      refine ⟨b*a, by rw [map_mul, Module.End.mul_apply, ha, hb], fun y hy => ?_⟩
      rw [map_mul, Module.End.mul_apply]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hb'
      · rw [ha' y hy, map_zero]
  obtain ⟨a,ha,ha'⟩ := h t
  have hw : W ≤ LinearMap.ker (S.wordAction a) := by
    rw [← ht, Submodule.span_le]
    exact fun y hy => LinearMap.mem_ker.mpr (ha' y hy)
  exact ⟨a,ha,fun y hy => LinearMap.mem_ker.mp (hw hy)⟩

theorem wordAction_mem (U : X.StableLattice) (a : Words) {x : X.Space} (hx : x ∈ U.val) :
    X.wordAction a x ∈ U.val := by
  have hi : (X.ofStable U).IsIntertwiner X U.val.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have he := intertwine_wordAction hi a ⟨x,hx⟩
  exact he ▸ ((X.ofStable U).wordAction a ⟨x,hx⟩ : U.val).property

/-- A nilpotence test for primary composition factors. For each vector `x` choose
an operator `P` fixing it and preserving submodules. If killing a finite-dimensional
space in `S` forces the corresponding operator followed by `P` to be nilpotent,
then all simple factors are equivalent to `S`. -/
theorem hasPrimaryCompositionFactors_of_word_nilpotence (hS : S.IsIrreducible)
    (htest : ∀ x : X.Space, ∃ (P : Module.End ℂ X.Space) (W : Submodule ℂ S.Space),
      P x = x ∧ (∀ U : X.StableLattice, ∀ y ∈ U.val, P y ∈ U.val) ∧ FiniteDimensional ℂ W ∧
      ∀ a : Words, (∀ s ∈ W, S.wordAction a s = 0) → IsNilpotent (P * X.wordAction a)) :
    X.HasPrimaryCompositionFactors S := by
  intro U V hUV
  have hJ : (X.subquotient U V).IsIrreducible := isIrreducibleGKModule_stableQuotient_of_covBy hUV
  by_contra hne
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
    (show ¬ (V.val : Set X.Space) ⊆ U.val from hUV.lt.not_ge)
  let q := (U.val.comap V.val.subtype).mkQ
  have hq : (X.ofStable V).IsIntertwiner (X.subquotient U V) q := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hi : (X.ofStable V).IsIntertwiner X V.val.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let v : V.val := ⟨x,hx⟩
  have hv : q v ≠ 0 := fun h => hx' ((Submodule.Quotient.mk_eq_zero (U.val.comap V.val.subtype)).mp h)
  obtain ⟨P,W,hP,hU,hW,hn⟩ := htest x
  obtain ⟨a,ha,ha'⟩ := exists_wordAction_fix_and_kill hJ hS hne hv W
  have hm : X.wordAction a x - x ∈ U.val := by
    let y : V.val := (X.ofStable V).wordAction a v
    have h : q (y - v) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (intertwine_wordAction hq a v).trans ha
    have h' : y - v ∈ U.val.comap V.val.subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp h
    have hy : V.val.subtype y = X.wordAction a x := intertwine_wordAction hi a v
    rw [Submodule.mem_comap, map_sub, hy] at h'
    exact h'
  let T := P * X.wordAction a
  have hTx : T x - x ∈ U.val := by
    simpa only [map_sub, hP, T, Module.End.mul_apply] using hU U _ hm
  have hp (n : ℕ) : (T ^ n) x - x ∈ U.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : T ((T ^ n) x - x) ∈ U.val := hU U _ (wordAction_mem U a ih)
      rw [map_sub] at h
      rw [pow_succ', Module.End.mul_apply]
      exact (sub_add_sub_cancel _ _ _ : T ((T ^ n) x) - T x + (T x - x) = _)
        ▸ U.val.add_mem h hTx
  obtain ⟨n,hn⟩ := hn a ha'
  change T ^ n = 0 at hn
  exact hx' (by simpa [hn] using hp n)

end Langlands.RealReductive.GKModule
