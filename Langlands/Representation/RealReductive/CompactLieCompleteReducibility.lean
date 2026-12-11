import Langlands.Algebra.WeylCompleteReducibility
import Langlands.Representation.RealReductive.ParabolicInductionParameters
import Mathlib.RingTheory.Flat.Basic

/-! # Reductivity and invariant complements for the compact Lie algebra -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open LieAlgebra Langlands.Algebra.LieCentralRadical

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The compact real Lie algebra has central radical by restricting the
positive trace form. -/
theorem hasCentralRadical_realKAlgebra : HasCentralRadical ℝ R.realKAlgebra := by
  let B := R.lieAlgebraDaggerTraceForm.restrict R.realKAlgebra.toSubmodule
  have h := R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm
  have hB : Langlands.Algebra.IsPositiveAdjointForm B (fun X : R.realKAlgebra => -X) := by
    refine ⟨?_, fun X Y => h.symm X Y, ?_, neg_neg⟩
    · intro X hX
      exact h.pos X (fun h => hX (Subtype.ext h))
    · intro X Y Z
      have hd : R.daggerLie (X : R.lieAlgebra) = -(X : R.lieAlgebra) :=
        Subtype.ext (R.mem_realKAlgebra.mp X.property)
      change R.lieAlgebraDaggerTraceForm ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ Z =
        R.lieAlgebraDaggerTraceForm Y ⁅-(X : R.lieAlgebra), (Z : R.lieAlgebra)⁆
      rw [← hd]
      exact h.lie _ _ _
  exact hB.hasCentralRadical

/-- Scalar extension of the compact real Lie algebra onto its image in the
complexification of the real reductive Lie algebra. -/
def kAlgebraComplexificationEquiv : (ℂ ⊗[ℝ] R.realKAlgebra) ≃ₗ⁅ℂ⁆ R.kAlgebra := by
  let f : (ℂ ⊗[ℝ] R.realKAlgebra) →ₗ[ℂ] R.kAlgebra := R.realKAlgebra.toSubmodule.toBaseChange ℂ
  have hf : Function.Injective f := by
    intro x y h
    apply Module.Flat.lTensor_preserves_injective_linearMap
      (M := ℂ) R.realKAlgebra.toSubmodule.subtype Subtype.val_injective
    exact congrArg Subtype.val h
  let e := LinearEquiv.ofBijective f ⟨hf, R.realKAlgebra.toSubmodule.toBaseChange_surjective ℂ⟩
  refine { e with map_lie' := ?_ }
  intro x y
  apply Subtype.ext
  let g := R.kAlgebra.incl.toLinearMap.comp f
  change g ⁅x, y⁆ = ⁅g x, g y⁆
  induction x using TensorProduct.inductionOn with
  | tmul a X =>
    induction y using TensorProduct.inductionOn with
    | tmul b Y => rfl
    | add y z hy hz =>
      simp only [LieRing.lie_add, map_add, hy, hz]
  | add x z hx hz =>
    simp only [LieRing.add_lie, map_add, hx, hz]

/-- The complex compact Lie algebra has central radical. -/
theorem hasCentralRadical_kAlgebra : HasCentralRadical ℂ R.kAlgebra := by
  let := R.hasCentralRadical_realKAlgebra
  let : HasCentralRadical ℂ (ℂ ⊗[ℝ] R.realKAlgebra) :=
    hasCentralRadical_baseChange_restrictScalars (k := ℝ) (F := ℝ) (K := ℂ)
      (L := R.realKAlgebra)
  exact hasCentralRadical_of_lieEquiv R.kAlgebraComplexificationEquiv

/-- In a finite-dimensional representation of the compact Lie algebra with
semisimple centre action, every invariant subspace has an invariant complement. -/
theorem exists_kAlgebra_invariant_complement {V : Type w} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hss : ∀ X ∈ center ℂ R.kAlgebra, (d X).IsSemisimple)
    (S : Submodule ℂ V) (hS : ∀ X x, x ∈ S → d X x ∈ S) :
    ∃ T : Submodule ℂ V, IsCompl S T ∧ ∀ X x, x ∈ T → d X x ∈ T := by
  let := R.hasCentralRadical_kAlgebra
  let : LieRingModule R.kAlgebra V :=
    { bracket := fun X x => d X x
      add_lie := fun X Y x => by
        change d (X + Y) x = d X x + d Y x
        rw [map_add, LinearMap.add_apply]
      lie_add := fun X x y => (d X).map_add x y
      leibniz_lie := fun X Y x => by
        change d X (d Y x) = d ⁅X, Y⁆ x + d Y (d X x)
        rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, sub_add_cancel] }
  let : LieModule ℂ R.kAlgebra V :=
    { smul_lie := fun c X x => by
        change d (c • X) x = c • d X x
        rw [map_smul, LinearMap.smul_apply]
      lie_smul := fun c X x => (d X).map_smul c x }
  let S' : LieSubmodule ℂ R.kAlgebra V := { S with lie_mem := fun {X x} hx => hS X x hx }
  obtain ⟨T, hT⟩ := Langlands.Algebra.WeylCompleteReducibility.exists_isCompl hss S'
  exact ⟨T.toSubmodule, LieSubmodule.isCompl_toSubmodule.mpr hT, fun X _ hx => T.lie_mem hx⟩

end Langlands.RealReductive.RealReductiveGroup
