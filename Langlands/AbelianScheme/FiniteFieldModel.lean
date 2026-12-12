import Langlands.AbelianScheme.BaseChangeCoherence
import Langlands.AbelianScheme.SubalgebraDescentProof
import Mathlib.FieldTheory.PrimitiveElement

/-! # Finite field models of abelian schemes over algebraic extensions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

variable (F : Type u) [Field F] {k : Type u} [Field k] [Algebra F k]

/-- The abelian scheme descends to a finite intermediate field containing the specified set. -/
def HasFiniteFieldModel (A : AbelianScheme (Spec (CommRingCat.of k))) (s : Finset k) : Prop :=
    ∃ (L : IntermediateField F k), Finite L ∧ (s : Set k) ⊆ L ∧
      ∃ (A₀ : AbelianScheme (Spec (CommRingCat.of L))),
        Nonempty (A ≅ (baseChange (Spec.map (CommRingCat.ofHom (algebraMap L k)))).obj A₀)

/-- Over an algebraic extension of a finite field, an abelian scheme has a model
over a finite intermediate field that can contain any prescribed finite set. -/
theorem exists_finiteFieldModel [Finite F] [Algebra.IsAlgebraic F k]
    (A : AbelianScheme (Spec (CommRingCat.of k))) (s : Finset k) :
    HasFiniteFieldModel F A s := by
  classical
  obtain ⟨R, ⟨t, ht⟩, B, ⟨e⟩⟩ := subalgebraDescent (CommRingCat.of k) A
  let L := IntermediateField.adjoin F ((t ∪ s : Finset k) : Set k)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
  have hR : R ≤ L.toSubalgebra.restrictScalars ℤ := by
    rw [← ht]
    apply Algebra.adjoin_le
    intro x hx
    exact IntermediateField.subset_adjoin F _ (Finset.mem_union_left s hx)
  let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hR).toRingHom)
  let c := Spec.map (CommRingCat.ofHom (algebraMap L k))
  have hbc : c ≫ b = Spec.map (CommRingCat.ofHom (algebraMap R k)) := by
    rw [← Spec.map_comp]
    rfl
  refine ⟨L, Module.finite_of_finite F, ?_, (baseChange b).obj B, ⟨?_⟩⟩
  · intro x hx
    exact IntermediateField.subset_adjoin F _ (Finset.mem_union_right t hx)
  · exact e ≪≫ (hbc ▸ baseChangeCompIso b c B)

end Langlands.AbelianScheme
