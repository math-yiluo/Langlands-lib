import Langlands.GroupScheme.Torus.CocharacterCoefficientDescent
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Algebraic descent for restriction of invariant functions -/

noncomputable section

open scoped TensorProduct
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Chevalley

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k]

/-- The coordinate algebra of a vector space is normal. -/
theorem symmetric_normal (V : Type u) [AddCommGroup V] [Module k V] :
    IsIntegrallyClosed (SymmetricAlgebra k V) := by
  let e := SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis k V)
  have : IsIntegrallyClosed (MvPolynomial (Module.Free.ChooseBasisIndex k V) k) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

/-- Extending the coefficients in a symmetric algebra to a domain preserves integrality
of the corresponding affine space. -/
theorem tensor_domain (B V : Type u) [CommRing B] [Algebra k B] [IsDomain B]
    [AddCommGroup V] [Module k V] : IsDomain (B ⊗[k] SymmetricAlgebra k V) := by
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[k] B)
    (SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis k V))
  let f := (MvPolynomial.scalarRTensorAlgEquiv (R := k) (N := B)
    (σ := Module.Free.ChooseBasisIndex k V)).toRingEquiv
  exact (e.toRingEquiv.trans f).injective.isDomain (e.toRingEquiv.trans f)

variable {C L : Type u} [CommRing C] [Algebra k C] [IsIntegrallyClosed C]
    [Field L] [Algebra k L]

private theorem mem_of_integral (D : Subalgebra k L) [IsIntegrallyClosed D] (t : L)
    (ht : IsIntegral D t)
    (he : ∀ (A : Type u) [CommRing A] [Algebra k A] (i j : L →ₐ[k] A),
      (∀ x : D, i x = j x) → i t = j t) : t ∈ D := by
  let K := FractionRing D
  let : Algebra K L := FractionRing.liftAlgebra D L
  have : IsScalarTower D K L := FractionRing.isScalarTower_liftAlgebra D L
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k D K, ← IsScalarTower.algebraMap_apply D K L]
    exact IsScalarTower.algebraMap_apply k D L a
  let i := (Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] L).restrictScalars k
  let j := (Algebra.TensorProduct.includeRight : L →ₐ[K] L ⊗[K] L).restrictScalars k
  have hij : ∀ x : D, i x = j x := by
    intro x
    change algebraMap D L x ⊗ₜ[K] (1 : L) = 1 ⊗ₜ[K] algebraMap D L x
    rw [IsScalarTower.algebraMap_apply D K L, Algebra.TensorProduct.tmul_one_eq_one_tmul]
  have h : t ⊗ₜ[K] (1 : L) = 1 ⊗ₜ[K] t := he _ i j hij
  obtain ⟨a, ha⟩ := CocharacterDescent.mem_range_algebraMap_of_tmul_one_eq_one_tmul h
  have ha' : IsIntegral D a := isIntegral_algebraMap_iff (B := L) |>.mp (ha.symm ▸ ht)
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha'
  rw [← IsScalarTower.algebraMap_apply D K L] at ha
  exact ha ▸ c.property

/-- A value in a field is in the image of a normal domain if it is integral over that
image and takes the same value under any pair of algebra maps agreeing on the image. -/
theorem descend (e : C →ₐ[k] L) (hinj : Function.Injective e) (t : L)
    (ht : IsIntegral e.toRingHom.range t)
    (he : ∀ (A : Type u) [CommRing A] [Algebra k A] (i j : L →ₐ[k] A),
      i.comp e = j.comp e → i t = j t) : ∃ c, e c = t := by
  have : IsIntegrallyClosed e.range :=
    IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective e hinj).toRingEquiv
  apply mem_of_integral e.range t ht
  intro A _ _ i j h
  exact he A i j (AlgHom.ext fun c => h ⟨e c, c, rfl⟩)

end Langlands.Ngo.Chevalley
