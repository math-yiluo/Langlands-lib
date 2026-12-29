import Langlands.GroupTheory.CocycleSplittingUniversal
import Langlands.GroupTheory.CocycleSplittingTensor

/-! # Extension cocycles as linear forms on tensor invariants -/

noncomputable section

universe u

open CategoryTheory
open scoped MonoidalCategory TensorProduct

namespace Langlands.NormalizedTwoCocycle.SplittingModule

open Tate

set_option backward.isDefEq.respectTransparency false
attribute [-instance] ULift.module

variable {G A : Type u} [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
    (c : NormalizedTwoCocycle G A) (D : Rep.{u} Scalars.{u} G)

local notation "V" => (splitting c ⊗ D : Rep _ G)

/-- The norm of the tensor of the universal crossed homomorphism and a lattice vector. -/
def normSymbol (x : c.Extension) : D →ₗ[Scalars.{u}] (V).ρ.invariants :=
  (normToInvariants V).comp (TensorProduct.mk Scalars.{u} (splitting c) D (symbol c x))

theorem normSymbol_apply (x : c.Extension) (d : D) :
    normSymbol c D x d = normToInvariants V (symbol c x ⊗ₜ[Scalars.{u}] d) := rfl

private lemma tensor_action (g : G) (s : splitting c) (d : D) :
    (V).ρ g (s ⊗ₜ[Scalars.{u}] d) = (splitting c).ρ g s ⊗ₜ[Scalars.{u}] D.ρ g d :=
  TensorProduct.map_tmul _ _ _ _

omit [Fintype G] in
private lemma cancel_action (g : G) (d : D) : D.ρ g (D.ρ g⁻¹ d) = d := by
  rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The inverse on the argument of the second term gives the contragredient action. -/
theorem normSymbol_mul (x y : c.Extension) (d : D) :
    normSymbol c D (x * y) d = normSymbol c D x d + normSymbol c D y (D.ρ x.right⁻¹ d) := by
  simp only [normSymbol_apply, symbol_mul, TensorProduct.add_tmul, map_add]
  congr 1
  apply Subtype.ext
  change (V).ρ.norm ((splitting c).ρ x.right (symbol c y) ⊗ₜ[Scalars.{u}] d) =
    (V).ρ.norm (symbol c y ⊗ₜ[Scalars.{u}] D.ρ x.right⁻¹ d)
  rw [← (V).ρ.norm_self_apply x.right (symbol c y ⊗ₜ[Scalars.{u}] D.ρ x.right⁻¹ d),
    tensor_action, cancel_action]

attribute [-instance] ULift.smulLeft ULift.distribSMul ULift.distribMulAction
    ULift.smulZeroClass ULift.mulAction ULift.smulWithZero ULift.mulActionWithZero

variable {B : Type u} [AddCommGroup B] [Module Scalars.{u} B]

/-- The dual cocycle condition is precisely the condition to evaluate an
invariant form on the tensors of the universal symbols. -/
theorem exists_invariant_lift (z : c.Extension → D →ₗ[Scalars.{u}] B)
    (hz : ∀ x y d, z (x * y) d = z x d + z y (D.ρ x.right⁻¹ d)) :
    ∃ f : V →ₗ[Scalars.{u}] B, (∀ x d, f (symbol c x ⊗ₜ[Scalars.{u}] d) = z x d) ∧
      ∀ g, f.comp ((V).ρ g) = f := by
  let act : G → (D →ₗ[Scalars.{u}] B) →ₗ[Scalars.{u}] (D →ₗ[Scalars.{u}] B) :=
    fun g => LinearMap.lcomp Scalars.{u} B (D.ρ g⁻¹)
  have ha : act 1 = LinearMap.id := by
    ext l d
    change l (D.ρ (1 : G)⁻¹ d) = l d
    rw [inv_one, map_one, Module.End.one_apply]
  obtain ⟨u, ⟨hu, he⟩, -⟩ := existsUnique_symbol_lift c act ha z
    (fun x y => LinearMap.ext (hz x y))
  refine ⟨TensorProduct.lift u, ?_, ?_⟩
  · intro x d
    exact LinearMap.congr_fun (hu x) d
  · intro g
    apply TensorProduct.ext'
    intro s d
    change u ((splitting c).ρ g s) (D.ρ g d) = u s d
    rw [he]
    change u s (D.ρ g⁻¹ (D.ρ g d)) = u s d
    apply congrArg (u s)
    rw [← LinearMap.comp_apply, ← Rep.ρ_mul, inv_mul_cancel, map_one, Module.End.one_apply]

variable [Module.Free Scalars.{u} D]

/-- Norm symbols determine a homomorphism on the invariant subgroup. -/
theorem normSymbol_ext (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass c))
    {f f' : (V).ρ.invariants →ₗ[Scalars.{u}] B}
    (h : ∀ x d, f (normSymbol c D x d) = f' (normSymbol c D x d)) : f = f' := by
  have he : f.comp (normToInvariants V) = f'.comp (normToInvariants V) := by
    apply TensorProduct.curry_injective
    apply symbol_ext c
    exact fun x => LinearMap.ext (h x)
  apply LinearMap.ext
  intro v
  obtain ⟨t, rfl⟩ := (splitting_tensor_norm_bijective c D hc).2 v
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective (V).ρ t
  exact LinearMap.congr_fun he w

/-- Every cocycle for the dual action admits a unique linear form on the
invariants of the splitting module with lattice coefficients. -/
theorem existsUnique_normSymbol_lift
    (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass c))
    (z : c.Extension → D →ₗ[Scalars.{u}] B)
    (hz : ∀ x y d, z (x * y) d = z x d + z y (D.ρ x.right⁻¹ d)) :
    ∃! f : (V).ρ.invariants →ₗ[Scalars.{u}] B, ∀ x d, f (normSymbol c D x d) = z x d := by
  obtain ⟨u, hu, he⟩ := exists_invariant_lift c D z hz
  let e := LinearEquiv.ofBijective (coinvariantNorm V) (splitting_tensor_norm_bijective c D hc)
  let l := Representation.Coinvariants.lift (V).ρ u he
  let f := l.comp e.symm.toLinearMap
  have hf (x : c.Extension) (d : D) : f (normSymbol c D x d) = z x d := by
    change l (e.symm (e (Representation.Coinvariants.mk (V).ρ (symbol c x ⊗ₜ[Scalars.{u}] d)))) = _
    rw [e.symm_apply_apply]
    exact hu x d
  exact ⟨f, hf, fun _ h => normSymbol_ext c D hc (fun x d => (h x d).trans (hf x d).symm)⟩

end Langlands.NormalizedTwoCocycle.SplittingModule
