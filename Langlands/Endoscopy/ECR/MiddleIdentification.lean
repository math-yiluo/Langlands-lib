import Langlands.Endoscopy.ECR.MiddleExtension
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Mirabolic.MixedProducts
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Selecting the middle representation on a tensor constituent -/

noncomputable section
namespace Langlands.Endoscopy.ECR.MiddleIdentification
open ProductFactorization MixedProductTensor FiniteTensor
open scoped TensorProduct
universe a b u v w t
variable {H : Type a} {K : Type b} [Group H] [Group K]
    {V : Type u} [AddCommGroup V] [Module ℂ V] {S : Type v} [AddCommGroup S] [Module ℂ S]
    {W : Type w} [AddCommGroup W] [Module ℂ W] {R : Type t} [AddCommGroup R] [Module ℂ R]
    {ρ : Representation ℂ (H × K) V} {σ : Representation ℂ H S} {π : Representation ℂ K W}
    {τ : Representation ℂ H R} (e : (external σ π).Equiv ρ)

/-- Each contraction against a functional on the second factor yields an
intertwiner into the first factor. -/
def contraction (f : τ.IntertwiningMap (ρ.comp (MonoidHom.inl H K)))
    (l : Module.Dual ℂ W) : τ.IntertwiningMap σ where
  toLinearMap := contractRight l ∘ₗ e.symm.toLinearMap ∘ₗ f.toLinearMap
  isIntertwining' h := by
    ext r
    change contractRight l (e.symm (f (τ h r))) = σ h (contractRight l (e.symm (f r)))
    rw [f.isIntertwining]
    change contractRight l (e.symm (ρ (h,1) (f r))) = _
    have he : e.symm (ρ (h,1) (f r)) = external σ π (h,1) (e.symm (f r)) :=
      e.symm.toIntertwiningMap.isIntertwining _ _ (h,1) (f r)
    rw [he, external_apply]
    change contractRight l (TensorProduct.map (σ h) (π 1) _) = _
    rw [map_one]
    exact contractRight_map l (σ h) _

include e in
/-- A different irreducible outer type has zero multiplicity here. -/
theorem no_match (hs : σ.IsIrreducible) (ht : τ.IsIrreducible)
    (hne : ¬ Nonempty (τ.Equiv σ)) (f : τ.IntertwiningMap (ρ.comp (MonoidHom.inl H K))) :
    f = 0 := by
  let := hs
  let := ht
  ext r
  change f r = 0
  apply e.symm.injective
  rw [map_zero]
  apply eq_zero_of_contractRight
  intro l
  have hz := (Representation.IsIrreducible.bijective_or_eq_zero (contraction e f l)).resolve_left
    fun h => hne ⟨(contraction e f l).ofBijective h⟩
  exact congrArg (fun a : τ.IntertwiningMap σ => a r) hz

private theorem forward (g : H × K) (x : S ⊗[ℂ] W) :
    e (external σ π g x) = ρ g (e x) := e.toIntertwiningMap.isIntertwining _ _ g x

/-- A vector in the second representation defines a copy of the first. -/
def insert : π.IntertwiningMap (multiplicityRepresentation ρ σ) where
  toLinearMap := {
    toFun w := {
      toLinearMap := e.toLinearMap ∘ₗ (TensorProduct.mk ℂ S W).flip w
      isIntertwining' h := by
        ext s
        change e (σ h s ⊗ₜ[ℂ] w) = ρ (h,1) (e (s ⊗ₜ[ℂ] w))
        rw [← forward e, external_tmul]
        simp }
    map_add' u v := by
      ext s
      change e (s ⊗ₜ[ℂ] (u + v)) = e (s ⊗ₜ[ℂ] u) + e (s ⊗ₜ[ℂ] v)
      rw [TensorProduct.tmul_add, map_add]
    map_smul' c v := by
      ext s
      change e (s ⊗ₜ[ℂ] (c • v)) = c • e (s ⊗ₜ[ℂ] v)
      rw [TensorProduct.tmul_smul, map_smul] }
  isIntertwining' k := by
    ext w s
    change e (s ⊗ₜ[ℂ] π k w) = ρ (1,k) (e (s ⊗ₜ[ℂ] w))
    rw [← forward e, external_tmul]
    simp

private theorem contract_swap (l : Module.Dual ℂ W) (p : Module.Dual ℂ S) (x : S ⊗[ℂ] W) :
    l (contractRight p (TensorProduct.comm ℂ S W x)) = p (contractRight l x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [TopologicalSpace H]

/-- The vector is recovered by evaluating at one nonzero vector of the
outer representation and contracting against a dual vector. -/
theorem insert_bijective (ha : IsAdmissible σ) (hi : σ.IsIrreducible) :
    Function.Bijective (insert e) := by
  let := hi
  let : Nontrivial S := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) σ.asModule
  obtain ⟨s,hs⟩ := exists_ne (0 : S)
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hs
  let recover (f : σ.IntertwiningMap (ρ.comp (MonoidHom.inl H K))) :=
    contractRight p (TensorProduct.comm ℂ S W (e.symm (f s)))
  have left : Function.LeftInverse recover (insert e) := by
    intro w
    change contractRight p (TensorProduct.comm ℂ S W (e.symm (e (s ⊗ₜ[ℂ] w)))) = w
    rw [e.symm_apply_apply, TensorProduct.comm_tmul, contractRight_tmul, hp, one_smul]
  refine ⟨left.injective, fun f => ⟨recover f, ?_⟩⟩
  ext x
  apply e.symm.injective
  change e.symm (e (x ⊗ₜ[ℂ] recover f)) = e.symm (f x)
  rw [e.symm_apply_apply, ← sub_eq_zero]
  apply eq_zero_of_contractRight
  intro l
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism σ ha hi (contraction e f l)
  have hr (y : S) : contractRight l (e.symm (f y)) = c • y :=
    congrArg (fun a : σ.IntertwiningMap σ => a y) hc
  dsimp only [recover]
  rw [map_sub, contractRight_tmul, contract_swap, hr, hr, map_smul, hp, smul_eq_mul,
    mul_one, sub_self]

def equiv (ha : IsAdmissible σ) (hi : σ.IsIrreducible) :
    π.Equiv (multiplicityRepresentation ρ σ) :=
  (insert e).ofBijective (insert_bijective e ha hi)

variable [TopologicalSpace K]

theorem admissible (ha : IsAdmissible σ) (hi : σ.IsIrreducible) (hp : IsAdmissible π)
    (e : (external σ π).Equiv ρ) : IsAdmissible (multiplicityRepresentation ρ σ) :=
  isAdmissible_of_equiv (equiv e ha hi) hp

end Langlands.Endoscopy.ECR.MiddleIdentification
