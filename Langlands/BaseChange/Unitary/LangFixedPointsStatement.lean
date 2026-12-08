import Langlands.Galois.Local.SeparableUnramifiedCompletionFrobenius
import Langlands.Galois.Local.SeparableUnramifiedStatement
import Mathlib.Algebra.Ring.Aut
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Fixed points of completed unramified Frobenius -/

noncomputable section

universe u

open IsLocalRing Matrix ValuativeRel
open Langlands.LocalGalois Langlands.LocalGalois.Separable
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Arithmetic Frobenius on the fraction ring of the completed unramified integers. -/
def fractionArithmeticFrobenius : RingAut (FractionRing (Integers F)) :=
  IsFractionRing.ringEquivOfRingEquiv (arithmeticFrobenius F).toRingEquiv

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

/-- The embeddings of a finite unramified field and its integers into the completed field
and completed integers, together with the restriction of arithmetic Frobenius. -/
def FrobeniusFixedExtension (m : ℕ) : Prop :=
  ∃ (E : IntermediateField F (SeparableClosure F))
    (i : extensionIntegers F E →+* Integers F) (j : E →+* FractionRing (Integers F))
    (τ : E ≃ₐ[F] E),
    ArithmeticUnramified F E ∧
    Module.finrank F E = m ∧
    IsGalois F E ∧
    Function.Injective i ∧ Function.Injective j ∧
    (∀ σ : E ≃ₐ[F] E, ∃ r : ℕ, τ ^ r = σ) ∧
    (∀ x : baseIntegers F, i (algebraMap (baseIntegers F) (extensionIntegers F E) x) =
      algebraMap 𝒪[F] (Integers F) (RingEquiv.subringCongr (localNormedField_integer F) x)) ∧
    (∀ x : extensionIntegers F E, j (x : E) = algebraMap (Integers F) _ (i x)) ∧
    (∀ x : E, fractionArithmeticFrobenius F (j x) = j (τ x)) ∧
    {x | ((arithmeticFrobenius F).toRingEquiv ^ m) x = x} = Set.range i ∧
    {x | (fractionArithmeticFrobenius F ^ m) x = x} = Set.range j ∧
    ∀ n : ℕ, {g : GL (Fin n) (FractionRing (Integers F)) |
      GeneralLinearGroup.map (fractionArithmeticFrobenius F ^ m).toRingHom g = g} =
      Set.range (GeneralLinearGroup.map j)

/-- Completed unramified integers are a complete DVR. The fixed rings, fields and
matrix groups of positive Frobenius powers come from finite unramified extensions. -/
def FixedPointsArithmeticFrobeniusPowStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    ∃ _ : IsDomain (Integers F),
      IsDiscreteValuationRing (Integers F) ∧
      IsAdicComplete (maximalIdeal (Integers F)) (Integers F) ∧
      {x | arithmeticFrobenius F x = x} = Set.range (algebraMap 𝒪[F] (Integers F)) ∧
      ∀ m : ℕ, 0 < m → FrobeniusFixedExtension F m

end Langlands.BaseChange.Unitary
