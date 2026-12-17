import Langlands.Ngo.ToralCoverFreeProof
import Langlands.CommutativeAlgebra.GradedRegularSubalgebraPolynomialProof
import StacksFrontier.RingTheory.RegularRing.FaithfullyFlatDescent
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! # Polynomiality of the toral invariant ring -/

set_option autoImplicit false
noncomputable section

open MvPolynomial Langlands.CommutativeAlgebra
universe u v w z
namespace Langlands.Ngo

theorem toralPolynomiality_of (free : ToralCoverFreeStatement.{u,v,w,z})
    (poly : GradedRegularSubalgebraPolynomialStatement.{u}) :
    ToralPolynomialityStatement.{u,v,w,z} := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b h
  obtain ⟨basis⟩ := free k ι X Y P b h
  let := Module.Free.of_basis basis
  let := Module.Finite.of_basis basis
  let B := Module.finBasis ℤ X
  let e := toralCoordinates k B
  let A := (toralInvariants k P).map e.toAlgHom
  let f : toralInvariants k P ≃ₐ[k] A := e.subalgebraMap _
  have ht : IsRegularRing (toralAlgebra k X) := IsRegularRing.of_ringEquiv e.symm.toRingEquiv
  have hr : IsRegularRing (toralInvariants k P) :=
    IsRegularRing.stacks_of_faithfullyFlat (toralAlgebra k X)
  have hf : Module.Finite A (MvPolynomial (Fin (Module.finrank ℤ X)) k) :=
    Module.Finite.of_equiv_equiv f.toRingEquiv e.toRingEquiv (by ext; rfl)
  have hc : ∀ d p, p ∈ A → homogeneousComponent d p ∈ A := by
    rintro d _ ⟨p, hp, rfl⟩
    exact ⟨_, toralInvariants_component B P ⟨p, hp⟩ d, e.apply_symm_apply _⟩
  obtain ⟨g, d, hd⟩ := poly k _ A hc (IsRegularRing.of_ringEquiv f.toRingEquiv) hf
  refine ⟨⟨g.trans f.symm, d, fun i => (hd i).1, fun B' i => ?_⟩⟩
  apply toralCoordinates_change_homogeneous B B'
  change IsHomogeneous ((f (f.symm (g (MvPolynomial.X i)))).val) (d i)
  rw [f.apply_symm_apply]
  exact (hd i).2

/-- Homogeneous basic invariants exist in the full character rank. -/
theorem toralPolynomiality : ToralPolynomialityStatement.{u,v,w,z} :=
  toralPolynomiality_of toralCoverFree gradedRegularSubalgebraPolynomial

end Langlands.Ngo
