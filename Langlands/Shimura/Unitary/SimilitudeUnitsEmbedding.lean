import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.Shimura.Unitary.UnitaryGroupScheme

/-!
# Similitudes as a closed subgroup of the algebra units

The multiplier of a similitude is recovered from the product of its unit
with its image under the involution. Over a field a coefficient of the
identity in a finite basis is invertible, so this recovery is algebraic on
every coefficient algebra. The same calculation with the inverse recovers
the inverse multiplier.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open Langlands.GroupScheme MvPolynomial

variable {k A : Type} [Field k] [Ring A] [Algebra k A]
  {d : ℕ} (basis : Module.Basis (Fin d) k A) (star : AlgebraInvolution k A)

private def underlyingUnitNatTrans : star.similitudeFunctor ⟶ FiniteAlgebraUnits.functor k A where
  app S := GrpCat.ofHom (star.baseChange S).underlyingUnit
  naturality _ _ _ := rfl

/-- The homomorphism forgetting the multiplier of a similitude. -/
def toAlgebraUnits :=
  Corepresented.groupSchemeMap (R := CommRingCat.of k)
    (F := AlgebraInvolution.similitudeFunctor.{0, 0, 0} star)
    (G := FiniteAlgebraUnits.functor k A) (B := star.similitudeCoordinateAlgebra basis)
    (C := FiniteAlgebraUnits.coordinateAlgebra basis)
    (star.similitudeCorepresentableBy basis)
    (FiniteAlgebraUnits.corepresentableBy basis) (underlyingUnitNatTrans star)

section Closed

private theorem coordinate_scalar {S : Type} [CommRing S] [Algebra k S] (z : S)
    (i : Fin d) : coordinate basis (algebraMap S (S ⊗[k] A) z) i =
      algebraMap k S (basis.repr (1 : A) i) * z := by
  change (Algebra.TensorProduct.basis S basis).repr (z ⊗ₜ[k] (1 : A)) i = _
  rw [Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
    smul_eq_mul, mul_comm]

variable [Nontrivial A]

private theorem unitCoordinateMap_surjective :
    Function.Surjective (FiniteAlgebraUnits.unitCoefficientMap basis
      (star.universalUnit basis)) := by
  classical
  let B := FiniteAlgebraUnits.candidateRing basis
  let S := star.similitudeCoordinateRing basis
  let q : B →ₐ[k] S := FiniteAlgebraUnits.unitCoefficientMap basis (star.universalUnit basis)
  let u := FiniteAlgebraUnits.algebraicUniversalUnit basis
  have hu : Units.map (changeCoefficients (A := A) q).toMonoidHom u =
      star.universalUnit basis := FiniteAlgebraUnits.algebraicPoint_unitCoefficientMap basis _
  have hcoord (v : (B ⊗[k] A)ˣ) (i : Fin d) :
      coordinate basis ((Units.map (changeCoefficients (A := A) q).toMonoidHom v).val) i ∈
        q.range :=
    ⟨coordinate basis v.val i, (coordinate_changeCoefficients basis q v.val i).symm⟩
  obtain ⟨i, hi⟩ : ∃ i, basis.repr (1 : A) i ≠ 0 := by
    by_contra! h
    apply (one_ne_zero : (1 : A) ≠ 0)
    apply basis.repr.injective
    ext j
    simpa using h j
  have hmult (v : (B ⊗[k] A)ˣ) (x : (star.baseChange S).similitudes)
      (hv : Units.map (changeCoefficients (A := A) q).toMonoidHom v = x.val.1) :
      (x.val.2 : S) ∈ q.range := by
    refine ⟨(basis.repr (1 : A) i)⁻¹ • coordinate basis
      (v.val * star.baseChange B v.val) i, ?_⟩
    have hv' : changeCoefficients q v.val = x.val.1.val := congrArg Units.val hv
    have hx := ((star.baseChange S).mem_similitudes_iff x.val).mp x.property
    change q (_ • _) = _
    rw [map_smul q, ← coordinate_changeCoefficients, _root_.map_mul,
      star.changeCoefficients_involution, hv', hx]
    rw [coordinate_scalar, Algebra.smul_def (R := k) (A := S), ← mul_assoc, ← _root_.map_mul,
      inv_mul_cancel₀ hi, _root_.map_one, one_mul]
  have hvar (j : SimilitudeVariable (Fin d)) : star.similitudeQuotient basis (X j) ∈ q.range := by
    have hid (j' : SimilitudeVariable (Fin d)) :
        star.similitudeQuotient basis (X j') =
          star.similitudeValues basis (star.universalSimilitude basis) j' := by
      have h := star.similitudeHom_quotient basis (star.universalSimilitude basis) (X j')
      rwa [star.similitudeHom_universalSimilitude, AlgHom.id_apply, aeval_X] at h
    have huinv : Units.map (changeCoefficients (A := A) q).toMonoidHom u⁻¹ =
        (star.universalUnit basis)⁻¹ := by rw [map_inv, hu]
    rw [hid]
    cases j with
    | unit j =>
        change coordinate basis (star.universalUnit basis).val j ∈ q.range
        simpa only [hu] using hcoord u j
    | unitInv j =>
        change coordinate basis ((star.universalUnit basis)⁻¹ : (S ⊗[k] A)ˣ).val j ∈ q.range
        simpa only [huinv] using hcoord u⁻¹ j
    | multiplier =>
        exact hmult u (star.universalSimilitude basis) hu
    | multiplierInv =>
        exact hmult u⁻¹ (star.universalSimilitude basis)⁻¹ huinv
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (star.similitudeIdeal basis) y
  change star.similitudeQuotient basis p ∈ q.range
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [← algebraMap_eq, AlgHom.commutes]
      exact q.range.algebraMap_mem a
  | add p p' hp hp' =>
      rw [map_add]
      exact q.range.add_mem hp hp'
  | mul_X p j hp =>
      rw [_root_.map_mul]
      exact q.range.mul_mem hp (hvar j)

/-- Over a field, forgetting the multiplier is a closed immersion into the
actual group scheme of units of the nontrivial algebra. -/
theorem toAlgebraUnits_isClosedImmersion :
    IsClosedImmersion (toAlgebraUnits basis star).hom.hom.left := by
  unfold toAlgebraUnits
  rw [Corepresented.groupSchemeMap_hom]
  apply IsClosedImmersion.spec_of_surjective
  change Function.Surjective (FiniteAlgebraUnits.unitCoefficientMap basis
    (star.similitudePoint basis (AlgHom.id k _)).val.1)
  rw [star.similitudePoint_id]
  exact unitCoordinateMap_surjective basis star

end Closed

end Langlands.Shimura.AlgebraInvolution.SchemeModel
