import Langlands.Ngo.ToralQuotient
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Invariant.Basic

/-! # Finiteness of the toral Weyl quotient

The finite part of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.1,
pp. 8–9, in split lattice coordinates over an arbitrary commutative ring.
-/

set_option autoImplicit false

open AlgebraicGeometry

universe u v w z

namespace Langlands.Ngo

/-- The toral polynomial algebra is finite over the Weyl invariants, even when
the order of the Weyl group is not invertible in the base ring. -/
theorem toralAlgebra_finite (R : Type u) (X : Type v) [CommRing R] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ι : Type w) (Y : Type z) [AddCommGroup Y]
    (P : RootDatum ι X Y) [Finite P.weylGroup] :
    Module.Finite (toralInvariants R P) (toralAlgebra R X) := by
  let : MulSemiringAction P.weylGroup (toralAlgebra R X) :=
    { smul := fun w p => toralAction R P w p
      one_smul := fun p => DFunLike.congr_fun (map_one (toralAction R P)) p
      mul_smul := fun w w' p => DFunLike.congr_fun (map_mul (toralAction R P) w w') p
      smul_zero := fun w => map_zero (toralAction R P w)
      smul_add := fun w => map_add (toralAction R P w)
      smul_one := fun w => map_one (toralAction R P w)
      smul_mul := fun w => map_mul (toralAction R P w) }
  let : Algebra.IsInvariant (toralInvariants R P) (toralAlgebra R X) P.weylGroup :=
    ⟨fun p hp => ⟨⟨p, hp⟩, rfl⟩⟩
  let e := SymmetricAlgebra.equivMvPolynomial ((Module.finBasis ℤ X).baseChange R)
  let : Algebra.FiniteType R (toralAlgebra R X) :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  let : Algebra.FiniteType (toralInvariants R P) (toralAlgebra R X) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  exact (Algebra.IsInvariant.isIntegral (toralInvariants R P) (toralAlgebra R X) P.weylGroup).finite

/-- The inclusion of the Weyl invariants is finite and induces a finite morphism. -/
theorem toralCoverFinite : ToralCoverFiniteStatement.{u, w, z} := by
  intro R X _ _ _ _ ι Y _ P _
  have h := toralAlgebra_finite R X ι Y P
  refine ⟨h, ?_⟩
  change IsFinite (Spec.map (CommRingCat.ofHom
    (algebraMap (toralInvariants R P) (toralAlgebra R X))))
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr h)

end Langlands.Ngo
