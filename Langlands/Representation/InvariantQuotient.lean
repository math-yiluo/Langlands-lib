import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Invariant quotients for a finite group of invertible order -/

noncomputable section
set_option autoImplicit false

universe r u v w t k

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule

namespace Langlands.Representation

variable {R : Type r} [CommRing R] {G : Type t} [Group G]
  {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]
  {P : Type w} [AddCommGroup P] [Module R P]
  (ρ : _root_.Representation R G M) (σ : _root_.Representation R G N)
  (τ : _root_.Representation R G P)
  (f : M →ₗ[R] N) (hf : ∀ g x, f (ρ g x) = σ g (f x))
  (q : N →ₗ[R] P) (hq : ∀ g x, q (σ g x) = τ g (q x))

/-- Restrict an equivariant linear map to fixed vectors. -/
def onInvariants (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    ρ.invariants →ₗ[R] σ.invariants :=
  (f.comp ρ.invariants.subtype).codRestrict σ.invariants fun x g =>
    (hf g x).symm.trans (congrArg f (x.property g))

variable [Finite G] (hG : IsUnit (Nat.card G : R))

include hG hf in
/-- Whenever the image of a vector is fixed, the vector may be replaced
by a fixed vector with the same image. -/
theorem invariant_lift (x : M) (hx : f x ∈ σ.invariants) :
    ∃ y : ρ.invariants, f y = f x := by
  let _ := Fintype.ofFinite G
  let a : R := ↑(hG.unit⁻¹)
  refine ⟨⟨a • ∑ g, ρ g x, ?_⟩, ?_⟩
  · intro g
    rw [map_smul, map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact congrArg (a • ·) (Equiv.sum_comp (Equiv.mulLeft g) (fun k => ρ k x))
  · change f (a • ∑ g, ρ g x) = _
    rw [map_smul, map_sum]
    have h (g : G) : f (ρ g x) = f x := (hf g x).trans (hx g)
    simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
    have ha : a * (Nat.card G : R) = 1 := hG.unit.inv_val
    rw [ha, one_smul]

include hG in
theorem onInvariants_surjective (hs : Function.Surjective f) :
    Function.Surjective (onInvariants ρ σ f hf) := by
  intro y
  obtain ⟨x, hx⟩ := hs y.val
  obtain ⟨z, hz⟩ := invariant_lift ρ σ f hf hG x (hx.symm ▸ y.property)
  exact ⟨z, Subtype.ext (hz.trans hx)⟩

include hG in
theorem onInvariants_exact (he : Function.Exact f q) :
    Function.Exact (onInvariants ρ σ f hf) (onInvariants σ τ q hq) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (he y.val).mp (congrArg Subtype.val hy)
    obtain ⟨z, hz⟩ := invariant_lift ρ σ f hf hG x (hx.symm ▸ y.property)
    exact ⟨z, Subtype.ext (hz.trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((he _).mpr ⟨x.val, rfl⟩)

/-- For an equivariant exact sequence ending in a surjection, taking invariants
commutes with the quotient when the group order is a unit. -/
def invariantQuotientEquiv (hG : IsUnit (Nat.card G : R)) (he : Function.Exact f q)
    (hs : Function.Surjective q) :
    (σ.invariants ⧸ LinearMap.range (onInvariants ρ σ f hf)) ≃ₗ[R] τ.invariants :=
  (Submodule.quotEquivOfEq _ _ (by
    ext x
    exact (onInvariants_exact ρ σ τ f hf q hq hG he x).symm)).trans
      ((onInvariants σ τ q hq).quotKerEquivOfSurjective (onInvariants_surjective σ τ q hq hG hs))

section Tensor

variable {K : Type k} [CommRing K] [Algebra K R]
  [Module K M] [IsScalarTower K R M] [Module K N] [IsScalarTower K R N]
  {V : Type w} [AddCommGroup V] [Module K V] (δ : _root_.Representation K G V)

/-- The diagonal action is linear over the larger ring acting on the first factor. -/
def diagonal : _root_.Representation R G (M ⊗[K] V) where
  toFun g := map (ρ g) (δ g)
  map_one' := by rw [map_one, map_one]; exact TensorProduct.AlgebraTensorModule.map_one
  map_mul' g h := by
    rw [map_mul, map_mul]
    exact TensorProduct.AlgebraTensorModule.map_mul _ _ _ _

omit [Finite G] in
include hf in
theorem tensor_intertwines (g : G) (x : M ⊗[K] V) :
    map f (LinearMap.id (R := K) (M := V)) (diagonal ρ δ g x) =
      diagonal σ δ g (map f LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m v =>
    change (f (ρ g m)) ⊗ₜ[K] (δ g v) = σ g (f m) ⊗ₜ[K] (δ g v)
    rw [hf]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The induced map of fixed tensor modules. -/
def onFixedTensor (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    (diagonal ρ δ).invariants →ₗ[R] (diagonal σ δ).invariants :=
  onInvariants _ _ (map f LinearMap.id) (tensor_intertwines ρ σ f hf δ)

/-- The action on the cokernel of an equivariant linear map. -/
def cokernelAction (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    _root_.Representation R G (N ⧸ LinearMap.range f) :=
  σ.quotient (LinearMap.range f) fun g _ hn => by
    obtain ⟨m, rfl⟩ := hn
    exact ⟨ρ g m, hf g m⟩

private theorem map_id_fun (V : Type w) [AddCommGroup V] [Module K V] :
    ⇑(map f (LinearMap.id (R := K) (M := V))) = ⇑((f.restrictScalars K).rTensor V) := by
  funext x
  induction x using TensorProduct.inductionOn with
  | tmul m v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Tensoring over `K` and then taking invariants commutes with cokernels.
The comparison is linear over `R`, which acts on the coefficient factor. -/
def fixedTensorQuotientEquiv (hG : IsUnit (Nat.card G : R)) :
    ((diagonal σ δ).invariants ⧸ LinearMap.range (onFixedTensor ρ σ f δ hf)) ≃ₗ[R]
      (diagonal (cokernelAction ρ σ f hf) δ).invariants := by
  let q := (LinearMap.range f).mkQ
  have hq : ∀ g x, q (σ g x) = cokernelAction ρ σ f hf g (q x) := fun _ _ => rfl
  refine invariantQuotientEquiv _ _ _ _ (tensor_intertwines ρ σ f hf δ) _
    (tensor_intertwines σ (cokernelAction ρ σ f hf) q hq δ) hG ?_ ?_
  · rw [map_id_fun, map_id_fun]
    have he : Function.Exact (f.restrictScalars K) (q.restrictScalars K) :=
      LinearMap.exact_map_mkQ_range f
    have hs : Function.Surjective (q.restrictScalars K) := (LinearMap.range f).mkQ_surjective
    exact rTensor_exact V he hs
  · rw [map_id_fun]
    have hs : Function.Surjective (q.restrictScalars K) := (LinearMap.range f).mkQ_surjective
    exact LinearMap.rTensor_surjective V hs

end Tensor

end Langlands.Representation
