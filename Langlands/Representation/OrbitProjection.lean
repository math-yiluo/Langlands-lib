import Langlands.Representation.InvariantQuotient
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Fixed tensors from values along a cyclic orbit -/

noncomputable section
set_option autoImplicit false

universe r u v w t k i

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule Module

namespace Langlands.Representation

variable {R : Type r} [CommRing R] {G : Type t} [Group G]
  {M : Type u} [AddCommGroup M] [Module R M]
  {N : Type v} [AddCommGroup N] [Module R N]
  {ρ : _root_.Representation R G M} {r : M →ₗ[R] N} {s : G} {γ : N →ₗ[R] N}

/-- Projecting all translates identifies `M` with functions on `G` whose left
translation by `s` is given on values by `γ`. -/
structure OrbitProjection (ρ : _root_.Representation R G M) (r : M →ₗ[R] N)
    (s : G) (γ : N →ₗ[R] N) : Prop where
  intertwine : ∀ x, γ (r x) = r (ρ s x)
  descend : ∀ F : G → N, (∀ g, γ (F g) = F (s * g)) → ∃! x, ∀ g, r (ρ g x) = F g

namespace OrbitProjection

theorem ext (h : OrbitProjection ρ r s γ) {x y : M} (he : ∀ g, r (ρ g x) = r (ρ g y)) : x = y := by
  apply (h.descend (fun g => r (ρ g x)) ?_).unique (fun _ => rfl) (fun g => (he g).symm)
  intro g
  rw [h.intertwine, map_mul]
  rfl

variable {K : Type k} [Field K] [Algebra K R]
  [Module K M] [IsScalarTower K R M] [Module K N] [IsScalarTower K R N]
  {V : Type w} [AddCommGroup V] [Module K V] {ι : Type i} [Fintype ι]

/-- Tensor extension acting only on the coefficient module. -/
abbrev coeffMap (V : Type w) [AddCommGroup V] [Module K V] (f : M →ₗ[R] N) :
    M ⊗[K] V →ₗ[R] N ⊗[K] V := map f (LinearMap.id (R := K) (M := V))

omit [Fintype ι] in
private theorem coord_map [DecidableEq ι] (b : Basis ι K V) (f : M →ₗ[R] N)
    (x : M ⊗[K] V) (i : ι) :
    TensorProduct.equivFinsuppOfBasisRight b (coeffMap (K := K) V f x) i =
      f (TensorProduct.equivFinsuppOfBasisRight b x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul m v =>
    rw [coeffMap, map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, LinearMap.map_smul_of_tower]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Descent along a cyclic orbit commutes with tensoring by a finite-dimensional space. -/
theorem descend_tensor (h : OrbitProjection ρ r s γ) (b : Basis ι K V) (F : G → N ⊗[K] V)
    (hF : ∀ g, coeffMap (K := K) V γ (F g) = F (s * g)) :
    ∃! x, ∀ g, coeffMap (K := K) V (r.comp (ρ g)) x = F g := by
  classical
  let P (i : ι) (g : G) := TensorProduct.equivFinsuppOfBasisRight b (F g) i
  have hp (i : ι) : ∃ z, ∀ g, r (ρ g z) = P i g := by
    apply (h.descend _ ?_).exists
    intro g
    unfold P
    rw [← coord_map b γ, hF]
  choose z hz using hp
  let e : M ⊗[K] V ≃ₗ[K] ι →₀ M := TensorProduct.equivFinsuppOfBasisRight b
  let y : ι →₀ M := Finsupp.equivFunOnFinite.symm z
  have hy (i : ι) : y i = z i := by simp [y]
  refine ⟨e.symm y, ?_, ?_⟩
  · intro g
    apply (TensorProduct.equivFinsuppOfBasisRight b).injective
    ext i
    rw [coord_map]
    change r (ρ g (e (e.symm y) i)) = P i g
    rw [e.apply_symm_apply, hy, hz]
  · intro x hx
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    rw [hy]
    apply h.ext
    intro g
    rw [hz]
    unfold P
    rw [← hx, coord_map]
    rfl

variable (τ : _root_.Representation K G V)

private abbrev act (N : Type v) [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]
    (g : G) := map (LinearMap.id (R := R) (M := N)) (τ g)

private theorem act_mul (g g' : G) (y : N ⊗[K] V) :
    act (R := R) τ N g (act (R := R) τ N g' y) = act (R := R) τ N (g * g') y := by
  induction y using TensorProduct.inductionOn with
  | tmul n v => rw [act, act, act, map_mul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem act_one (y : N ⊗[K] V) : act (R := R) τ N 1 y = y := by
  rw [act, map_one]
  exact LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.map_id (M := N) (N := V)
    (R := K) (A := R)) y

private theorem act_comm (g : G) (γ : N →ₗ[R] N) (y : N ⊗[K] V) :
    coeffMap (K := K) V γ (act (R := R) τ N g y) =
      act (R := R) τ N g (coeffMap (K := K) V γ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul n v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem eval_translate (g a : G) (x : M ⊗[K] V) :
    coeffMap (K := K) V (r.comp (ρ g)) (diagonal ρ τ a x) =
      act (R := R) τ N a (coeffMap (K := K) V (r.comp (ρ (g * a))) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m v => rw [map_mul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem eval_fixed (g : G) (x : (diagonal ρ τ).invariants) :
    coeffMap (K := K) V (r.comp (ρ g)) x.val =
      act (R := R) τ N g⁻¹ (coeffMap (K := K) V r x.val) := by
  have h := eval_translate (ρ := ρ) (r := r) τ g g⁻¹ x.val
  rw [x.property, mul_inv_cancel, map_one] at h
  exact h

/-- Projection onto the branch with its generator and the given action on the vector factor. -/
def project (h : OrbitProjection ρ r s γ) :
    (diagonal ρ τ).invariants →ₗ[R] (map γ (τ s)).fixedSubmodule :=
  ((coeffMap (K := K) V r).comp (diagonal ρ τ).invariants.subtype).codRestrict _ fun x => by
    have hi (z : M ⊗[K] V) : map γ (τ s) (coeffMap (K := K) V r z) =
        coeffMap (K := K) V r (diagonal ρ τ s z) := by
      induction z using TensorProduct.inductionOn with
      | tmul m v => change γ (r m) ⊗ₜ[K] τ s v = r (ρ s m) ⊗ₜ[K] τ s v; rw [h.intertwine]
      | add z t hz ht => simp only [map_add, hz, ht]
    exact (hi x.val).trans (congrArg _ (x.property s))

/-- Restriction to a branch identifies the fixed tensors with those fixed by
its generator, acting diagonally on the coefficient and vector factors. -/
def fixedEquiv (h : OrbitProjection ρ r s γ) (b : Basis ι K V) :
    (diagonal ρ τ).invariants ≃ₗ[R] (map γ (τ s)).fixedSubmodule := by
  have hlift (y : (map γ (τ s)).fixedSubmodule) : ∃! x, ∀ g,
      coeffMap (K := K) V (r.comp (ρ g)) x = act (R := R) τ N g⁻¹ y.val := by
    have hg : coeffMap (K := K) V γ y.val = act (R := R) τ N s⁻¹ y.val := by
      have hy : act (R := R) τ N s (coeffMap (K := K) V γ y.val) = y.val := by
        have H (z : N ⊗[K] V) : act (R := R) τ N s (coeffMap (K := K) V γ z) = map γ (τ s) z := by
          induction z using TensorProduct.inductionOn with
          | tmul n v => rfl
          | add z t hz ht => simp only [map_add, hz, ht]
        exact (H y.val).trans y.property
      have he := congrArg (act (R := R) τ N s⁻¹) hy
      rw [act_mul, inv_mul_cancel, act_one] at he
      exact he
    apply h.descend_tensor b
    intro g
    rw [act_comm, hg, act_mul, mul_inv_rev]
  apply LinearEquiv.ofBijective (project τ h)
  constructor
  · intro x y hxy
    have he : coeffMap (K := K) V r x.val = coeffMap (K := K) V r y.val := congrArg Subtype.val hxy
    apply Subtype.ext
    apply (hlift (project τ h y)).unique
    · intro g
      rw [eval_fixed, he]
      rfl
    · intro g
      exact eval_fixed τ g y
  · intro y
    obtain ⟨x, hx, hu⟩ := hlift y
    have hi : x ∈ (diagonal ρ τ).invariants := by
      intro a
      apply hu
      intro g
      rw [eval_translate, hx, act_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    refine ⟨⟨x, hi⟩, Subtype.ext ?_⟩
    have he := hx 1
    rw [map_one, inv_one, act_one] at he
    exact he

@[simp] theorem fixedEquiv_apply (h : OrbitProjection ρ r s γ) (b : Basis ι K V)
    (x : (diagonal ρ τ).invariants) :
    (fixedEquiv τ h b x).val = coeffMap (K := K) V r x.val := rfl

end OrbitProjection
end Langlands.Representation
