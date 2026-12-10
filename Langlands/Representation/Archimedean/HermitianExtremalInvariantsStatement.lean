import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Representation.Archimedean.HermitianGrading
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors

/-! # Extremal invariants for a Hermitian grading -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Algebra (dualLieRepresentation)

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L} (G : HermitianGrading P)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)

namespace HermitianGrading

/-- The vectors annihilated by every element of `𝔭⁺`. -/
def plusInvariants : Submodule ℂ V :=
  ⨅ X : G.plus, LinearMap.ker (π X)

/-- The vectors annihilated by every element of `𝔭⁻`. -/
def minusInvariants : Submodule ℂ V :=
  ⨅ X : G.minus, LinearMap.ker (π X)

/-- The span of the images of the `𝔭⁻` operators. -/
def minusImages : Submodule ℂ V :=
  ⨆ X : G.minus, LinearMap.range (π X)

@[simp] theorem mem_plusInvariants_iff {v : V} :
    v ∈ G.plusInvariants π ↔ ∀ X : G.plus, π X v = 0 := by
  simp [plusInvariants]

@[simp] theorem mem_minusInvariants_iff {v : V} :
    v ∈ G.minusInvariants π ↔ ∀ X : G.minus, π X v = 0 := by
  simp [minusInvariants]

theorem plusInvariants_stable (X : P.kAlgebra) {v : V} (hv : v ∈ G.plusInvariants π) :
    π X v ∈ G.plusInvariants π := by
  rw [mem_plusInvariants_iff] at hv ⊢
  intro Y
  have h := DFunLike.congr_fun (π.map_lie (X : L) (Y : L)) v
  have hXY := hv ⟨⁅(X : L), (Y : L)⁆, G.lie_mem_plus X.property Y.property⟩
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    hv Y, map_zero, zero_sub, hXY] at h
  exact neg_eq_zero.mp h.symm

/-- The induced compact Lie algebra representation on the `𝔭⁺`-invariants. -/
def plusInvariantLie : P.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (G.plusInvariants π) :=
  HarishChandraPair.restrictLieAction (π.comp P.kAlgebra.incl) (G.plusInvariants π)
    fun X _ hv => G.plusInvariants_stable π X hv

end HermitianGrading

/-- The `𝔭⁺`-invariants of an irreducible finite dimensional module form an irreducible
compact Lie algebra module. Evaluation against them identifies the `𝔭⁻`-invariants of
the contragredient with their dual. The pairing comes from the direct sum with
the span of the `𝔭⁻` images. -/
def HermitianExtremalInvariantsStatement : Prop :=
  ∀ (K : Type uK) [Group K] (L : Type uL) [LieRing L] [LieAlgebra ℂ L]
    (P : HarishChandraPair K L) (G : HermitianGrading P)
    (V : Type uV) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V), IsIrreducibleLieRepresentation π →
    IsCompl (G.plusInvariants π) (G.minusImages π) ∧
      IsIrreducibleLieRepresentation (G.plusInvariantLie π) ∧
      ∃ e : G.minusInvariants (dualLieRepresentation π) ≃ₗ[ℂ]
          Module.Dual ℂ (G.plusInvariants π),
        ∀ f v, e f v = f.val v.val

end Langlands.Archimedean
