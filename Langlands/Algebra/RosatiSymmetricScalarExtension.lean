import Langlands.Algebra.RosatiSymmetricQuotient
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Scalar extension of the Rosati-symmetric cotangent quotient -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.RosatiSymmetric

open TensorProduct

variable {K L A V : Type*} [CommRing K] [CommRing L] [Algebra K L] [Star A]
    [AddCommGroup V] [Module K V] (ρ : A → Module.End K V)

/-- Extend the indexed action operators to the new scalar ring. -/
def baseChangeAction (L : Type*) [CommRing L] [Algebra K L] (a : A) :
    Module.End L (L ⊗[K] V) :=
  (ρ a).baseChange L

local notation "Vₗ" => L ⊗[K] V
local notation "Tₗ" => Vₗ ⊗[L] Vₗ
local notation "ρₗ" => baseChangeAction ρ L
local notation "d" => AlgebraTensorModule.distribBaseChange K L V V

private theorem mem_of_tmul (B : Submodule L Tₗ) (f : Module.End L Tₗ)
    (h : ∀ (a b : L) (x y : V), f ((a ⊗ₜ[K] x) ⊗ₜ[L] (b ⊗ₜ[K] y)) ∈ B)
    (x y : Vₗ) : f (x ⊗ₜ[L] y) ∈ B := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y => exact h a b x y
    | add y z hy hz => rw [TensorProduct.tmul_add, map_add]; exact B.add_mem hy hz
  | add x z hx hz => rw [TensorProduct.add_tmul, map_add]; exact B.add_mem hx hz

private theorem baseChange_relations_map :
    ((relations ρ).baseChange L).map (d).toLinearMap = relations ρₗ := by
  apply le_antisymm
  · rw [relations, Submodule.baseChange_span, Submodule.map_span, Submodule.span_le]
    rintro z ⟨_, ⟨_, (⟨x, y, rfl⟩ | ⟨a, x, y, rfl⟩), rfl⟩, rfl⟩
    · simp only [LinearEquiv.coe_coe, mk_apply,
        map_sub, AlgebraTensorModule.distribBaseChange_tmul]
      exact Submodule.subset_span (Or.inl ⟨1 ⊗ₜ[K] x, 1 ⊗ₜ[K] y, rfl⟩)
    · simp only [LinearEquiv.coe_coe, mk_apply,
        map_sub, AlgebraTensorModule.distribBaseChange_tmul]
      exact Submodule.subset_span (Or.inr ⟨a, 1 ⊗ₜ[K] x, 1 ⊗ₜ[K] y, rfl⟩)
  · let : AddCommGroup Tₗ := TensorProduct.addCommGroup
    let B := ((relations ρ).baseChange L).map (d).toLinearMap
    change relations ρₗ ≤ B
    rw [relations, Submodule.span_le]
    rintro _ (⟨x, y, rfl⟩ | ⟨a, x, y, rfl⟩)
    · let f : Module.End L Tₗ :=
        (LinearMap.id : Module.End L Tₗ) - (TensorProduct.comm L Vₗ Vₗ).toLinearMap
      change f (x ⊗ₜ[L] y) ∈ B
      apply mem_of_tmul B f _ x y
      intro c e u v
      refine ⟨(c * e) ⊗ₜ[K] (u ⊗ₜ[K] v - v ⊗ₜ[K] u),
        Submodule.tmul_mem_baseChange_of_mem _ (Submodule.subset_span (Or.inl ⟨u, v, rfl⟩)), ?_⟩
      apply (d).symm.injective
      change (d).symm (d _) = (d).symm (f _)
      simp [f, TensorProduct.tmul_sub, mul_comm]
    · let f : Module.End L Tₗ :=
        TensorProduct.map (ρₗ a) LinearMap.id - TensorProduct.map LinearMap.id (ρₗ (star a))
      change f (x ⊗ₜ[L] y) ∈ B
      apply mem_of_tmul B f _ x y
      intro c e u v
      refine ⟨(c * e) ⊗ₜ[K] (ρ a u ⊗ₜ[K] v - u ⊗ₜ[K] ρ (star a) v),
        Submodule.tmul_mem_baseChange_of_mem _ (Submodule.subset_span (Or.inr ⟨a, u, v, rfl⟩)), ?_⟩
      apply (d).symm.injective
      change (d).symm (d _) = (d).symm (f _)
      simp [f, baseChangeAction, TensorProduct.tmul_sub, LinearMap.baseChange_tmul]

/-- The Rosati-symmetric tensor quotient commutes with extension of scalars. -/
def cotangentBaseChangeEquiv : (L ⊗[K] Cotangent ρ) ≃ₗ[L] Cotangent ρₗ :=
  (AlgebraTensorModule.tensorQuotientEquiv L K L (relations ρ)).trans
    (Submodule.Quotient.equiv _ _ d (baseChange_relations_map (L := L) ρ))

/-- Extending the scalar field preserves the cotangent dimension. -/
theorem finrank_cotangent_baseChange {k l : Type*} [Field k] [Field l] [Algebra k l]
    {V : Type*} [AddCommGroup V] [Module k V] (ρ : A → Module.End k V) :
    Module.finrank l (Cotangent (baseChangeAction ρ l)) = Module.finrank k (Cotangent ρ) := by
  let : AddCommGroup (V ⊗[k] V) := TensorProduct.addCommGroup
  let : AddCommGroup (Cotangent ρ) := Submodule.Quotient.addCommGroup (relations ρ)
  let : Module.Free k (Cotangent ρ) := Module.Free.of_divisionRing k _
  rw [← (cotangentBaseChangeEquiv (L := l) ρ).finrank_eq, Module.finrank_baseChange]

end Langlands.Algebra.RosatiSymmetric
