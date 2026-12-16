import Langlands.Ngo.ToralScalarExtension
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Scalar extension of toral functions and Weyl invariants -/

set_option autoImplicit false
noncomputable section

open scoped TensorProduct

universe u v w z t

namespace Langlands.Ngo

/-- Extend a coefficient map to the tensor product, using the scalar action
on the target through the new base ring. -/
private theorem liftCoefficients (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
    (m : A →+* B) (hm : ∀ r, m (algebraMap R A r) = algebraMap S B (algebraMap R S r)) :
    ∃ f : S ⊗[R] A →ₐ[S] B, ∀ s a, f (s ⊗ₜ[R] a) = s • m a := by
  let _ := Algebra.compHom B (algebraMap R S)
  let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  let m' : A →ₐ[R] B := { m with commutes' := hm }
  exact ⟨AlgHom.liftEquiv R S A B m', fun _ _ => rfl⟩

/-- Toral coordinates commute with arbitrary extension of scalars. -/
theorem toralAlgebra_scalarExtension (R : Type u) (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] (X : Type w) [AddCommGroup X] :
    ∃ e : S ⊗[R] toralAlgebra R X ≃ₐ[S] toralAlgebra S X,
      ∀ s f, e (s ⊗ₜ[R] f) = s • toralScalarMap R S X f := by
  obtain ⟨f, hf⟩ := liftCoefficients R S (toralScalarMap R S X) (toralScalarMap_algebraMap R S X)
  let l := ((SymmetricAlgebra.ι R (R ⊗[ℤ] X)).restrictScalars ℤ).comp
    (TensorProduct.mk ℤ R X 1)
  let g : toralAlgebra S X →ₐ[S] S ⊗[R] toralAlgebra R X :=
    SymmetricAlgebra.lift (LinearMap.liftBaseChange S
      (((TensorProduct.mk R S (toralAlgebra R X) 1).restrictScalars ℤ).comp l))
  have hg (x : X) : g (toralLinear S x) = 1 ⊗ₜ[R] toralLinear R x := by
    simp [g, toralLinear]
    rfl
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · apply toralAlgHom_ext
    intro x
    change f (g (toralLinear S x)) = toralLinear S x
    rw [hg, hf, one_smul, toralScalarMap_linear]
  · apply Algebra.TensorProduct.ext_ring
    apply toralAlgHom_ext
    intro x
    change g (f (1 ⊗ₜ[R] toralLinear R x)) = 1 ⊗ₜ[R] toralLinear R x
    rw [hf, one_smul, toralScalarMap_linear, hg]

section Fixed

variable {R : Type*} [CommRing R] (S : Type*) [AddCommGroup S] [Module R S]
    {V : Type*} [AddCommGroup V] [Module R V] {G : Type*} [Group G] [Fintype G]
    (a : G →* Module.End R V) (U : Submodule R V)
    (hU : ∀ v, v ∈ U ↔ ∀ g, a g v = v)

include hU in
/-- For a flat tensor factor the simultaneous fixed equations remain exact. -/
private theorem fixed_flat [Module.Flat R S] (x : S ⊗[R] V)
    (hx : ∀ g, (a g).lTensor S x = x) :
    ∃ y, U.subtype.lTensor S y = x := by
  classical
  let d : V →ₗ[R] G → V := LinearMap.pi fun g => a g - LinearMap.id
  have hd : Function.Exact U.subtype d := by
    intro v
    constructor
    · intro hv
      refine ⟨⟨v, (hU v).mpr fun g => ?_⟩, rfl⟩
      exact sub_eq_zero.mp (congrFun hv g)
    · rintro ⟨u, rfl⟩
      exact funext fun g => sub_eq_zero.mpr ((hU u).mp u.property g)
  apply (Module.Flat.lTensor_exact S hd x).mp
  let e := TensorProduct.piRight R R S (fun _ : G => V)
  apply e.injective
  rw [map_zero]
  funext g
  have h (z : S ⊗[R] V) : e (d.lTensor S z) g = (a g).lTensor S z - z := by
    induction z using TensorProduct.inductionOn with
    | tmul s v =>
      change s ⊗ₜ[R] (a g v - v) = s ⊗ₜ[R] a g v - s ⊗ₜ[R] v
      rw [TensorProduct.tmul_sub]
    | add u v hu hv => rw [map_add, map_add, Pi.add_apply, hu, hv, map_add, add_sub_add_comm]
  rw [h, hx, sub_self, Pi.zero_apply]

include hU in
/-- Tensoring the inclusion of the fixed submodule is injective and its image
contains every fixed tensor, by flatness or by a split projection. -/
private theorem fixed_tensor (h : Module.Flat R S ∨ IsUnit (Nat.card G : R)) :
    Function.Injective (U.subtype.lTensor S) ∧
      ∀ x : S ⊗[R] V, (∀ g, (a g).lTensor S x = x) → ∃ y, U.subtype.lTensor S y = x := by
  rcases h with hflat | hunit
  · exact ⟨Module.Flat.lTensor_preserves_injective_linearMap _ U.injective_subtype,
      fixed_flat S a U hU⟩
  rw [Nat.card_eq_fintype_card] at hunit
  obtain ⟨c, hc⟩ := hunit.exists_left_inv
  let p : V →ₗ[R] V := c • ∑ g, a g
  have hp (v : V) : p v ∈ U := by
    apply (hU (p v)).mpr
    intro g
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    apply congrArg (c • ·)
    simpa only [Equiv.coe_mulLeft, map_mul, Module.End.mul_apply] using
      Equiv.sum_comp (Equiv.mulLeft g) (fun k => a k v)
  let q := p.codRestrict U hp
  have hq : q.comp U.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change p u = u.val
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, (hU u).mp u.property,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hc, one_smul]
  constructor
  · have left : Function.LeftInverse (q.lTensor S) (U.subtype.lTensor S) := by
      intro x
      rw [← LinearMap.lTensor_comp_apply, hq, LinearMap.lTensor_id_apply]
    exact left.injective
  · intro x hx
    refine ⟨q.lTensor S x, ?_⟩
    rw [← LinearMap.lTensor_comp_apply]
    change (LinearMap.lTensorHom S (c • ∑ g, a g)) x = x
    rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    change c • (∑ g, (a g).lTensor S x) = x
    simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hc, one_smul]

end Fixed

/-- The coefficient maps give the toral and invariant algebra comparisons. -/
theorem toralScalarExtension : ToralScalarExtensionStatement.{u, v, w, z, t} := by
  intro R S _ _ _ X _ ι Y _ P _ h
  let _ := Fintype.ofFinite P.weylGroup
  obtain ⟨e, he⟩ := toralAlgebra_scalarExtension R S X
  refine ⟨⟨e, fun v => (he 1 v).trans (one_smul S _)⟩, ?_⟩
  let a := AlgHom.toEnd.comp (toralAction R P)
  let U := (toralInvariants R P).toSubmodule
  obtain ⟨hinj, him⟩ := fixed_tensor S a U (fun _ => Iff.rfl) h
  have equivariant (g : P.weylGroup) (x : S ⊗[R] toralAlgebra R X) :
      e ((a g).lTensor S x) = toralAction S P g (e x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s v =>
      change e (s ⊗ₜ[R] toralAction R P g v) = _
      rw [he, he, toralScalarMap_action, map_smul]
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  obtain ⟨f, hf⟩ := liftCoefficients R S (invariantScalarMap R S P)
    (fun r => Subtype.ext (toralScalarMap_algebraMap R S X r))
  have comm (x : S ⊗[R] (toralInvariants R P)) :
      (f x).val = e (U.subtype.lTensor S x) := by
    induction x using TensorProduct.inductionOn with
    | tmul s v =>
      rw [hf, LinearMap.lTensor_tmul, he]
      rfl
    | add u v hu hv => rw [map_add, Subalgebra.coe_add, hu, hv, map_add, map_add]
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩, fun v => (hf 1 v).trans (one_smul S _)⟩
  · intro x y hxy
    apply hinj
    apply e.injective
    rw [← comm, ← comm, hxy]
  · intro v
    obtain ⟨x, hx⟩ := e.surjective v.val
    have hfixed (g : P.weylGroup) : (a g).lTensor S x = x := by
      apply e.injective
      rw [equivariant, hx, v.property g]
    obtain ⟨y, hy⟩ := him x hfixed
    refine ⟨y, Subtype.ext ?_⟩
    rw [comm, hy, hx]

end Langlands.Ngo
