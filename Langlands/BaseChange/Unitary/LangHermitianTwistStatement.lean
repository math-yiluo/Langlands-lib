import Langlands.BaseChange.Unitary.LangGeneralLinearStatement
import Langlands.Algebra.UnitaryDiscriminant.Lifts

/-! # The integral Hermitian-twisted Lang equation -/

noncomputable section

universe u

open ValuativeRel Langlands.GroupTheory Langlands.UnitaryDiscriminant
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

/-- Inverse transpose as an involutive group automorphism. -/
def inverseTransposeAut {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] :
    MulAut (GL I R) where
  __ := invTranspose (R := R) (I := I)
  invFun := invTranspose
  left_inv := invTranspose_invTranspose
  right_inv := invTranspose_invTranspose

/-- Entrywise Frobenius followed by inverse transpose and conjugation by `J`. -/
def hermitianTwist (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (J : GL (Fin n) (Integers F)) :
    MulAut (GL (Fin n) (Integers F)) :=
  MulAut.conj J * inverseTransposeAut * generalLinearArithmeticFrobenius F n

/-- The Hermitian twist squares to matrix Frobenius squared, and its positive powers
have surjective Lang maps. -/
def LangSurjectiveHermitianTwistStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (J : GL (Fin n) (Integers F)),
    (generalLinearArithmeticFrobenius F n J).val.transpose = J.val →
    hermitianTwist F n J ^ 2 = generalLinearArithmeticFrobenius F n ^ 2 ∧
      ∀ m : ℕ, 0 < m → LangSurjective ((hermitianTwist F n J ^ m :
        MulAut (GL (Fin n) (Integers F))))

end Langlands.BaseChange.Unitary
