import Langlands.Galois.Local.SeparableUnramifiedCompletionFrobenius
import Langlands.GroupTheory.LangFixedOrbit
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # The integral general linear Lang equation -/

noncomputable section

universe u

open ValuativeRel Langlands.GroupTheory
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

/-- Apply a coefficient automorphism entrywise to an invertible matrix. -/
def generalLinearCoeffAut {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (φ : R ≃+* R) : MulAut (GL I R) :=
  Units.mapEquiv φ.mapMatrix.toMulEquiv

/-- Matrix arithmetic Frobenius over the completed maximal unramified integers. -/
def generalLinearArithmeticFrobenius (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    MulAut (GL (Fin n) (Integers F)) :=
  generalLinearCoeffAut (arithmeticFrobenius F).toRingEquiv

/-- The Lang map for every positive power of arithmetic Frobenius on integral matrices. -/
def LangSurjectiveGeneralLinearStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n m : ℕ), 0 < m →
    LangSurjective ((generalLinearArithmeticFrobenius F n ^ m :
      MulAut (GL (Fin n) (Integers F))))

end Langlands.BaseChange.Unitary
