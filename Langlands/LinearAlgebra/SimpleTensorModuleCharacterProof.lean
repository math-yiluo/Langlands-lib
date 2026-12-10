import Langlands.LinearAlgebra.SimpleTensorModuleCharacter
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-! # A commutative tensor factor acts by a character: proof

This module proves `SimpleTensorModuleCharacterStatement`. See
`SimpleTensorModuleCharacterProof.md`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.LinearAlgebra

universe u v w x

section Central

variable {k : Type u} {A : Type v} {B : Type w} [CommRing k] [CommRing A] [Algebra k A]
  [Ring B] [Algebra k B]

/-- For a commutative algebra `A`, every element `a ⊗ 1` is central in `A ⊗[k] B`. -/
theorem tmul_one_mul_comm (a : A) (z : A ⊗[k] B) :
    (a ⊗ₜ[k] (1 : B)) * z = z * (a ⊗ₜ[k] (1 : B)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a' b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm a a',
      one_mul, mul_one]
  | add y z hy hz => rw [mul_add, add_mul, hy, hz]

variable {M : Type x} [AddCommGroup M] [Module (A ⊗[k] B) M]

/-- For a commutative algebra `A`, the action of `a ⊗ 1` on an `A ⊗[k] B`-module is an
`A ⊗[k] B`-linear endomorphism. -/
def tmulOneEnd (a : A) : Module.End (A ⊗[k] B) M where
  toFun m := (a ⊗ₜ[k] (1 : B)) • m
  map_add' m n := smul_add _ m n
  map_smul' z m := by
    change (a ⊗ₜ[k] (1 : B)) • z • m = z • (a ⊗ₜ[k] (1 : B)) • m
    rw [← mul_smul, ← mul_smul, tmul_one_mul_comm]

theorem tmulOneEnd_apply (a : A) (m : M) :
    tmulOneEnd (k := k) (B := B) a m = (a ⊗ₜ[k] (1 : B)) • m := rfl

end Central

/-- Over an algebraically closed field, a commutative tensor factor `A` acts on a
finite-dimensional simple `A ⊗[k] B`-module by a character, and the module stays simple over
`B` acting through `b ↦ 1 ⊗ b`. -/
theorem simpleTensorModuleCharacter : SimpleTensorModuleCharacterStatement.{u, v, w, x} := by
  intro k A B M _ _ _ _ _ _ _ _ _ _ _ hM
  have hNon : Nontrivial M := IsSimpleModule.nontrivial (A ⊗[k] B) M
  -- Schur's lemma: each central operator `a ⊗ 1` is a scalar.
  have hscalar : ∀ a : A, ∃ t : k, ∀ m : M, (a ⊗ₜ[k] (1 : B) : A ⊗[k] B) • m = t • m := by
    intro a
    obtain ⟨t, ht⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed
      (A := A ⊗[k] B) (V := M) k).2 (tmulOneEnd a)
    refine ⟨t, fun m => ?_⟩
    have hm := LinearMap.congr_fun ht m
    rw [Module.algebraMap_end_apply, tmulOneEnd_apply] at hm
    exact hm.symm
  choose χ hχ using hscalar
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hinj : ∀ s t : k, s • m₀ = t • m₀ → s = t := fun s t h => smul_left_injective k hm₀ h
  have h1 : χ 1 = 1 := by
    apply hinj
    rw [← hχ, ← Algebra.TensorProduct.one_def, one_smul, one_smul]
  have hmul : ∀ a b : A, χ (a * b) = χ a * χ b := by
    intro a b
    apply hinj
    calc χ (a * b) • m₀ = ((a * b) ⊗ₜ[k] (1 : B) : A ⊗[k] B) • m₀ := (hχ _ _).symm
      _ = (a ⊗ₜ[k] (1 : B) : A ⊗[k] B) • (b ⊗ₜ[k] (1 : B) : A ⊗[k] B) • m₀ := by
          rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      _ = (χ a * χ b) • m₀ := by
          rw [hχ b, smul_comm, hχ a, smul_smul, mul_comm (χ b)]
  have h0 : χ 0 = 0 := by
    apply hinj
    rw [← hχ, TensorProduct.zero_tmul, zero_smul, zero_smul]
  have hadd : ∀ a b : A, χ (a + b) = χ a + χ b := by
    intro a b
    apply hinj
    rw [← hχ, TensorProduct.add_tmul, add_smul, add_smul, hχ, hχ]
  have hcomm : ∀ r : k, χ (algebraMap k A r) = r := by
    intro r
    apply hinj
    rw [← hχ, ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul]
  let χ' : A →ₐ[k] k :=
    { toFun := χ
      map_one' := h1
      map_mul' := hmul
      map_zero' := h0
      map_add' := hadd
      commutes' := hcomm }
  refine ⟨⟨χ', hχ⟩, ?_⟩
  let _instB : Module B M :=
    Module.compHom M (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
  -- Every `B`-submodule is stable under `A ⊗[k] B`.
  have hstable : ∀ (N : Submodule B M) (z : A ⊗[k] B) (m : M), m ∈ N → z • m ∈ N := by
    intro N z m hm
    have hk : ∀ (c : k) (y : M), y ∈ N → c • y ∈ N := by
      intro c y hy
      have hy' : (algebraMap k B c) • y ∈ N := N.smul_mem _ hy
      have e : (algebraMap k B c) • y = c • y := by
        change (Algebra.TensorProduct.includeRight (algebraMap k B c) : A ⊗[k] B) • y = c • y
        rw [AlgHom.commutes, algebraMap_smul]
      rwa [e] at hy'
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have hsplit : (a ⊗ₜ[k] b : A ⊗[k] B) = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hb : ((1 : A) ⊗ₜ[k] b : A ⊗[k] B) • m ∈ N := N.smul_mem b hm
      rw [hsplit, mul_smul, hχ]
      exact hk _ _ hb
    | add y z hy hz => rw [add_smul]; exact N.add_mem hy hz
  refine { eq_bot_or_eq_top := fun N => ?_ }
  let N' : Submodule (A ⊗[k] B) M :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun z m hm => hstable N z m hm }
  rcases eq_bot_or_eq_top N' with h | h
  · left
    rw [eq_bot_iff]
    intro m hm
    have : m ∈ N' := hm
    rw [h] at this
    exact (Submodule.mem_bot _).mpr ((Submodule.mem_bot _).mp this)
  · right
    rw [eq_top_iff]
    intro m _
    have : m ∈ N' := by rw [h]; exact Submodule.mem_top
    exact this

end Langlands.LinearAlgebra
