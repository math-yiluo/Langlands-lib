import Langlands.Representation.Archimedean.RealLeviSlices

/-! # Separation of finite tuples from inequivalent simple modules -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.GKModuleDensity

open Submodule LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

private theorem exists_smul_zero_eq {R : Type*} {D E : Type u} [Ring R]
    [AddCommGroup D] [Module R D] [IsSimpleModule R D]
    [AddCommGroup E] [Module R E] [IsSimpleModule R E]
    (hne : ¬ Nonempty (D ≃ₗ[R] E)) {a b : ℕ} (x : Fin a → D) (y : Fin b → E) :
    ∃ r : R, (∀ i, r • x i = 0) ∧ ∀ j, r • y j = y j := by
  classical
  let I := Fin a ⊕ Fin b
  let M : I → Type _ := Sum.elim (fun _ => D) (fun _ => E)
  let (i : I) : AddCommGroup (M i) := by cases i <;> dsimp [M] <;> infer_instance
  let (i : I) : Module R (M i) := by cases i <;> dsimp [M] <;> infer_instance
  let (i : I) : IsSimpleModule R (M i) := by cases i <;> dsimp [M] <;> infer_instance
  let v : ∀ i, M i := Sum.rec x y
  let w : ∀ i, M i := Sum.rec (fun _ => 0) y
  let S := Submodule.span R {v}
  obtain ⟨T, hT⟩ := exists_isCompl S
  let P := T.projection S hT.symm
  have hker : LinearMap.ker P = S := Submodule.ker_projection hT.symm
  let C (i j : I) := LinearMap.proj i ∘ₗ P ∘ₗ LinearMap.single R M j
  have hcoord (i : I) (t : ∀ j, M j) : P t i = ∑ j, C i j (t j) := by
    change (LinearMap.proj i ∘ₗ P) t = ∑ j, C i j (t j)
    conv_lhs => rw [← LinearMap.sum_single_apply M t]
    rw [map_sum]
    rfl
  have hDE (i : Fin a) (j : Fin b) : C (.inr j) (.inl i) = 0 := by
    rcases (C (.inr j) (.inl i)).bijective_or_eq_zero with h | h
    · exact (hne ⟨LinearEquiv.ofBijective (C (.inr j) (.inl i)) h⟩).elim
    · exact h
  have hED (i : Fin a) (j : Fin b) : C (.inl i) (.inr j) = 0 := by
    rcases (C (.inl i) (.inr j)).bijective_or_eq_zero with h | h
    · exact (hne ⟨(LinearEquiv.ofBijective (C (.inl i) (.inr j)) h).symm⟩).elim
    · exact h
  have hPv : P v = 0 := by
    rw [← LinearMap.mem_ker, hker]
    exact Submodule.mem_span_singleton_self v
  have hPw : P w = 0 := by
    funext i
    cases i with
    | inl i =>
      rw [hcoord]
      apply Finset.sum_eq_zero
      rintro (j | j) _
      · exact map_zero (C (.inl i) (.inl j))
      · rw [hED, LinearMap.zero_apply]
    | inr i =>
      rw [← hPv, hcoord, hcoord]
      apply Finset.sum_congr rfl
      rintro (j | j) _
      · rw [hDE, LinearMap.zero_apply, LinearMap.zero_apply]
      · rfl
  have hw : w ∈ S := hker ▸ LinearMap.mem_ker.mpr hPw
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨r, fun i => congrFun hr (.inl i), fun j => congrFun hr (.inr j)⟩

variable {K L : Type*} {D E : Type u} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  {ρD : Representation ℂ K D} {πD : L →ₗ⁅ℂ⁆ Module.End ℂ D}
  {ρE : Representation ℂ K E} {πE : L →ₗ⁅ℂ⁆ Module.End ℂ E}

private theorem simple_freeAlgebra (ρ : Representation ℂ K D) (π : L →ₗ⁅ℂ⁆ Module.End ℂ D)
    (hirr : IsIrreducibleGKModule ρ π) :
    let := Module.compHom D (FreeAlgebra.lift ℂ (gens ρ π)).toRingHom
    IsSimpleModule (FreeAlgebra ℂ (K ⊕ L)) D := by
  let F := FreeAlgebra.lift ℂ (gens ρ π)
  let := Module.compHom D F.toRingHom
  let R := FreeAlgebra ℂ (K ⊕ L)
  have := hirr.1
  suffices hso : ∀ S : Submodule R D, S = ⊥ ∨ S = ⊤ by
    let h : IsSimpleOrder (Submodule R D) := { eq_bot_or_eq_top := hso }
    exact ⟨⟩
  intro S
  let S' : Submodule ℂ D :=
    { carrier := S
      zero_mem' := S.zero_mem
      add_mem' := S.add_mem
      smul_mem' := fun z v hv => by
        have hs := S.smul_mem (algebraMap ℂ R z) hv
        change F (algebraMap ℂ R z) v ∈ S at hs
        rwa [AlgHom.commutes, Module.algebraMap_end_apply] at hs }
  have hK (k : K) (v : D) (hv : v ∈ S') : ρ k v ∈ S' := by
    have hs := S.smul_mem (FreeAlgebra.ι ℂ (Sum.inl k)) hv
    change F (FreeAlgebra.ι ℂ (Sum.inl k)) v ∈ S at hs
    rwa [FreeAlgebra.lift_ι_apply] at hs
  have hL (X : L) (v : D) (hv : v ∈ S') : π X v ∈ S' := by
    have hs := S.smul_mem (FreeAlgebra.ι ℂ (Sum.inr X)) hv
    change F (FreeAlgebra.ι ℂ (Sum.inr X)) v ∈ S at hs
    rwa [FreeAlgebra.lift_ι_apply] at hs
  rcases hirr.2 S' hK hL with h | h
  · left
    ext v
    change v ∈ S' ↔ v = 0
    rw [h, Submodule.mem_bot]
  · right
    ext v
    change v ∈ S' ↔ True
    rw [h]
    exact iff_of_true Submodule.mem_top trivial

/-- If two irreducible modules for the compact and Lie actions are inequivalent, an element
of the free algebra of their common generators kills any given finite tuple from the first
and fixes any given finite tuple from the second. -/
theorem exists_separating_word (hD : IsIrreducibleGKModule ρD πD)
    (hE : IsIrreducibleGKModule ρE πE)
    (hne : ¬ ∃ e : D ≃ₗ[ℂ] E,
      (∀ k v, e (ρD k v) = ρE k (e v)) ∧ ∀ X v, e (πD X v) = πE X (e v))
    {a b : ℕ} (x : Fin a → D) (y : Fin b → E) :
    ∃ r : FreeAlgebra ℂ (K ⊕ L),
      (∀ i, FreeAlgebra.lift ℂ (gens ρD πD) r (x i) = 0) ∧
      ∀ j, FreeAlgebra.lift ℂ (gens ρE πE) r (y j) = y j := by
  let R := FreeAlgebra ℂ (K ⊕ L)
  let FD := FreeAlgebra.lift ℂ (gens ρD πD)
  let FE := FreeAlgebra.lift ℂ (gens ρE πE)
  let := Module.compHom D FD.toRingHom
  let := Module.compHom E FE.toRingHom
  let := simple_freeAlgebra ρD πD hD
  let := simple_freeAlgebra ρE πE hE
  have hs (r : R) (e : D ≃ₗ[R] E) (v : D) : e (FD r v) = FE r (e v) :=
    e.map_smul r v
  refine exists_smul_zero_eq (R := R) (fun ⟨e⟩ => hne ?_) x y
  let e' : D ≃ₗ[ℂ] E :=
    { e.toAddEquiv with
      map_smul' := fun z v => by
        have h := hs (algebraMap ℂ R z) e v
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
          Module.algebraMap_end_apply] at h
        exact h }
  refine ⟨e', ?_, ?_⟩
  · intro k v
    have h := hs (FreeAlgebra.ι ℂ (Sum.inl k)) e v
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h
    exact h
  · intro X v
    have h := hs (FreeAlgebra.ι ℂ (Sum.inr X)) e v
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h
    exact h

end Langlands.Archimedean.GKModuleDensity
