import Langlands.Representation.CyclicEigenbasis
import Langlands.Representation.OrbitProjection

/-! # The invariant lattice in a rotation basis -/

noncomputable section
set_option autoImplicit false

universe u v w t i k

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule Module

namespace Langlands.Representation.CyclicEigenbasis

variable {K : Type k} [Field K] {R : Type u} [CommRing R] [Algebra K R]
  {N : Type v} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
  {V : Type w} [AddCommGroup V] [Module K V] {ι : Type i} [Fintype ι]
  {e : ℕ} {ζ : K} {f : V →ₗ[K] V} {γ : N →ₗ[R] N}
  (b : CyclicEigenbasis ι f ζ e) (d : Basis (Fin e) R N)
  (hζ : IsPrimitiveRoot ζ e) (hd : ∀ j, γ (d j) = ζ ^ j.val • d j)

omit [Fintype ι] in
include hd in
theorem tensor_eigen (j : Fin e) (i : ι) :
    map γ f (d.tensorProduct b.basis (j, i)) =
      (ζ ^ j.val * (ζ ^ (b.weight i).val)⁻¹) • d.tensorProduct b.basis (j, i) := by
  rw [Basis.tensorProduct_apply, map_tmul, hd, b.eigen, TensorProduct.smul_tmul,
    smul_smul, TensorProduct.tmul_smul]

omit [Fintype ι] in
include hd in
theorem coord_tensor (j : Fin e) (i : ι) (x : N ⊗[K] V) :
    (d.tensorProduct b.basis).coord (j, i) (map γ f x) =
      (ζ ^ j.val * (ζ ^ (b.weight i).val)⁻¹) • (d.tensorProduct b.basis).coord (j, i) x := by
  classical
  let a := d.tensorProduct b.basis
  have H : (a.coord (j, i)).comp (map γ f) =
      (ζ ^ j.val * (ζ ^ (b.weight i).val)⁻¹) • a.coord (j, i) := by
    apply a.ext
    rintro ⟨l, k⟩
    rw [LinearMap.comp_apply, b.tensor_eigen d hd, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self_apply]
    split
    · rename_i h
      cases h
      rfl
    · simp
  exact LinearMap.congr_fun H x

omit [Fintype ι] in
theorem rotation_linearIndependent :
    LinearIndependent R (fun i => d (b.weight i) ⊗ₜ[K] b.basis i) := by
  have h := (d.tensorProduct b.basis).linearIndependent.comp (fun i => (b.weight i, i))
    (fun _ _ h => congrArg Prod.snd h)
  simpa only [Function.comp_def, Basis.tensorProduct_apply] using h

include hζ hd in
theorem rotation_span :
    Submodule.span R (Set.range fun i => d (b.weight i) ⊗ₜ[K] b.basis i) =
      (map γ f).fixedSubmodule := by
  classical
  have hpow (j : Fin e) : ζ ^ j.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Fin.pos j).ne')
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_fixedSubmodule_iff.mpr
    simpa only [Basis.tensorProduct_apply, mul_inv_cancel₀ (hpow _), one_smul] using
      b.tensor_eigen d hd (b.weight i) i
  · intro x hx
    let a := d.tensorProduct b.basis
    rw [← a.sum_repr x]
    apply Submodule.sum_mem
    rintro ⟨j, i⟩ _
    by_cases he : j = b.weight i
    · subst j
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨i, (Basis.tensorProduct_apply _ _ _ _).symm⟩
    · have hz : a.coord (j, i) x = 0 := by
        by_contra hn
        have h := b.coord_tensor d hd j i x
        rw [LinearMap.mem_fixedSubmodule_iff.mp hx] at h
        have h1 := smul_left_injective K hn (h.symm.trans (one_smul K _).symm)
        exact he (Fin.ext (hζ.pow_inj j.isLt (b.weight i).isLt
          ((mul_inv_eq_one₀ (hpow _)).mp h1)))
      rw [Basis.coord_apply] at hz
      rw [hz, zero_smul]
      exact Submodule.zero_mem _

/-- Pair each vector with the power of the branch parameter of the inverse weight. -/
def rotationBasis (hζ : IsPrimitiveRoot ζ e) (hd : ∀ j, γ (d j) = ζ ^ j.val • d j) :
    Basis ι R (map γ f).fixedSubmodule :=
  (Basis.span (b.rotation_linearIndependent d)).map (LinearEquiv.ofEq _ _ (b.rotation_span d hζ hd))

include hd hζ in
@[simp] theorem rotationBasis_apply (i : ι) :
    (b.rotationBasis d hζ hd i).val = d (b.weight i) ⊗ₜ[K] b.basis i := by
  rw [rotationBasis, Basis.map_apply, Basis.span_apply]
  rfl

end Langlands.Representation.CyclicEigenbasis

namespace Langlands.Representation.OrbitProjection

variable {K : Type k} [Field K] {R : Type u} [CommRing R] [Algebra K R]
  {G : Type t} [Group G]
  {M : Type*} [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
  {N : Type v} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
  {ρ : _root_.Representation R G M} {r : M →ₗ[R] N} {s : G} {γ : N →ₗ[R] N}
  {V : Type w} [AddCommGroup V] [Module K V] {ι : Type i} [Fintype ι]
  {e : ℕ} {ζ : K} {τ : _root_.Representation K G V}
  (h : OrbitProjection ρ r s γ) (b : CyclicEigenbasis ι (τ s) ζ e)
  (d : Basis (Fin e) R N) (hζ : IsPrimitiveRoot ζ e) (hd : ∀ j, γ (d j) = ζ ^ j.val • d j)

/-- The basis of fixed tensors defined by its projections to one branch. -/
def invariantBasis : Basis ι R (diagonal ρ τ).invariants :=
  (b.rotationBasis d hζ hd).map (h.fixedEquiv τ b.basis).symm

theorem project_invariantBasis (i : ι) :
    coeffMap (K := K) V r (h.invariantBasis b d hζ hd i).val =
      d (b.weight i) ⊗ₜ[K] b.basis i := by
  rw [← fixedEquiv_apply τ h b.basis, invariantBasis, Basis.map_apply,
    LinearEquiv.apply_symm_apply, CyclicEigenbasis.rotationBasis_apply]

end Langlands.Representation.OrbitProjection
