import Langlands.Ngo.StandardToralLift
import Langlands.Ngo.ToralZeroSubsystemProof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Ngo.ToralQuotientProof
import Langlands.Ngo.ToralTangentProof
import Langlands.CommutativeAlgebra.FiniteBijectivePoints
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # Choosing the toral lift by a Weyl translate -/

universe u v w z

open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Lifting through the finite invariant quotient does not require a
nonvanishing discriminant. -/
theorem exists_toralLift {ι : Type v} {X : Type w} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [Finite P.weylGroup] (a : toralInvariants k P →ₐ[k] k) :
    ∃ x : toralAlgebra k X →ₐ[k] k, x.comp (toralInvariants k P).val = a := by
  let := toralAlgebra_finite k X ι Y P
  let e := SymmetricAlgebra.equivMvPolynomial ((Module.finBasis ℤ X).baseChange k)
  let : Algebra.FiniteType k (toralAlgebra k X) :=
    Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective
  apply Langlands.CommutativeAlgebra.FiniteBijectivePoints.exists_algHom_comp_eq
    (toralInvariants k P).val Subtype.val_injective _ a
  change (algebraMap (toralInvariants k P) (toralAlgebra k X)).IsIntegral
  exact (Algebra.isIntegral_iff ..).mp inferInstance

/-- Move a lift into standard position without changing its restriction to invariants. -/
theorem standardToralLift : StandardToralLiftStatement.{u} := by
  intro k _ _ G _ p hc a
  obtain ⟨I, hI, ⟨c⟩⟩ := p.isSplitTorus.exists_cocharacterCoordinates
  let := Module.Finite.equiv c.symm
  let := Module.Free.of_equiv c.symm
  let := Module.Finite.equiv p.rootDatum.toPerfPair.symm
  let := Module.Free.of_equiv p.rootDatum.toPerfPair.symm
  let := p.isReduced
  obtain ⟨hfin, hu⟩ := weylOrderUnit k _ _ _ p.rootDatum p.base hc
  obtain ⟨x, hx⟩ := exists_toralLift p.rootDatum a
  let t : characterLattice p.torus →+ k :=
    { toFun := fun χ => x (toralLinear k χ)
      map_zero' := by simp [toralLinear]
      map_add' := by intro χ ψ; simp [toralLinear, TensorProduct.tmul_add] }
  obtain ⟨w, l, hl, hzero, _⟩ := toralZeroSubsystem p.rootDatum p.base hu t
  let y := x.comp (toralAction k p.rootDatum w)
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, hξ⟩ := (e k).surjective y
  refine ⟨ξ, y, l, hξ ▸ he k ξ, ?_, hl, ?_⟩
  · refine Eq.trans ?_ hx
    exact AlgHom.ext fun b => congrArg x (b.property w)
  · intro i
    change x (toralAction k p.rootDatum w (toralLinear k (p.rootDatum.root i))) = 0 ↔ _
    rw [toralAction_linear]
    exact hzero i

end Langlands.Ngo

#check @Langlands.Ngo.standardToralLift
#print axioms Langlands.Ngo.standardToralLift
