import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

noncomputable section

open scoped TensorProduct

namespace Langlands.LinearAlgebra

universe u v w x

/-- Over an algebraically closed field `k`, a commutative `k`-algebra `A` acts by
a `k`-algebra character on every finite-dimensional simple `A ⊗[k] B`-module.
The same module is simple over `B` acting through `b ↦ 1 ⊗ b`.
This is the commutative-factor case of Schur's lemma and the decomposition of
finite-dimensional simple tensor-product modules (Etingof et al., Corollaries
2.3.10 and 2.3.12 and Theorem 3.10.2(ii), pp. 12 and 56–57). -/
def SimpleTensorModuleCharacterStatement : Prop :=
  ∀ {k : Type u} {A : Type v} {B : Type w} {M : Type x} [Field k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    [AddCommGroup M] [Module k M] [FiniteDimensional k M] [Module (A ⊗[k] B) M]
    [IsScalarTower k (A ⊗[k] B) M],
    IsSimpleModule (A ⊗[k] B) M →
    (∃ χ : A →ₐ[k] k, ∀ (a : A) (m : M),
      ((a ⊗ₜ[k] (1 : B) : A ⊗[k] B) • m) = χ a • m) ∧
    letI : Module B M :=
      Module.compHom M (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
    IsSimpleModule B M

end Langlands.LinearAlgebra
