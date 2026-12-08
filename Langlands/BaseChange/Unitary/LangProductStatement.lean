import Langlands.GroupTheory.LangFixedOrbit
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Prod

/-! # Exchange and product statements for Lang maps -/

universe u v

namespace Langlands.BaseChange.Unitary

open Langlands.GroupTheory (LangSurjective)

/-- Exchange the two copies with the specified coefficient identifications. -/
def langExchangeAut {K : Type u} [Group K] (φ ι : MulAut K) : MulAut (K × K) :=
  (MulEquiv.prodComm (M := K) (N := K)).trans (MulEquiv.prodCongr ι (φ.trans ι.symm))

/-- The exchange automorphism squares to the diagonal action and both Lang maps are onto. -/
def LangSurjectiveExchangeStatement : Prop :=
  ∀ {K : Type u} [Group K] (φ ι : MulAut K), Commute φ ι → LangSurjective φ →
    langExchangeAut φ ι ^ 2 = MulEquiv.prodCongr φ φ ∧
      LangSurjective (langExchangeAut φ ι) ∧ LangSurjective ((langExchangeAut φ ι ^ 2 : MulAut (K × K)))

/-- Lang surjectivity passes to the automorphism acting factor by factor. -/
def LangSurjectivePiStatement : Prop :=
  ∀ {I : Type v} {K : I → Type u} [∀ i, Group (K i)] (φ : ∀ i, MulAut (K i)),
    (∀ i, LangSurjective (φ i)) → LangSurjective (MulEquiv.piCongrRight φ)

/-- The exchange and product assertions used for products of integral linear groups. -/
def LangProductStatement : Prop :=
  LangSurjectiveExchangeStatement.{u} ∧ LangSurjectivePiStatement.{u, v}

end Langlands.BaseChange.Unitary
