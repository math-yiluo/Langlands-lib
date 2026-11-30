import Langlands.Correspondence.Laumon.BoundaryMonodromyRestriction
import Langlands.Correspondence.Laumon.BoundaryStalkFamily
import Langlands.Correspondence.Laumon.PlaceCompletionProof
import WeilConjectures.AlgebraicGeometry.Curve.AdelicStructureSheaf
import WeilConjectures.AlgebraicGeometry.CurveCoverBase

/-! # Boundary stalks and inertia on a smooth curve -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

private theorem primeIdealOf_ne_bot_of_isClosed {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] (f : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f]
    {W : C.Opens} [Nonempty W] (hW : IsAffineOpen W) {z : C} (hzW : z ∈ W)
    (hz : IsClosed ({z} : Set C)) : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal ≠ ⊥ := by
  intro hp
  have hη : hW.primeIdealOf ⟨z, hzW⟩ =
      hW.primeIdealOf ⟨genericPoint C, genericPoint_mem_open C W⟩ := by
    apply PrimeSpectrum.ext
    rw [hp, hW.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    rfl
  have hzη := congrArg (fun x ↦ hW.fromSpec x) hη
  rw [hW.fromSpec_primeIdealOf, hW.fromSpec_primeIdealOf] at hzη
  change z = genericPoint C at hzη
  have hdim := ringKrullDim_stalk_eq_one_of_smoothOfRelativeDimension_one f hz
  rw [hzη] at hdim
  change ringKrullDim C.functionField = 1 at hdim
  rw [ringKrullDim_eq_zero_of_field] at hdim
  exact zero_ne_one hdim

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- At a closed point of a smooth curve, local monodromy is the restricted generic
monodromy, and the direct-image stalk is the inertia-invariant part of the generic stalk.
The completion comparison identifies the inertia and residue actions, and the stalk
specializations commute with conjugation of the place. -/
theorem boundaryStalkInertia : BoundaryStalkInertiaStatement.{u} := by
  intro k _ _ ℓ _ _ C _ _ _ U _ F z hz W _ hW hzW
  let g := C ↘ Spec (.of k)
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian g
  have hdim := topologicalKrullDim_le_of_smoothOfRelativeDimension g 1
  have hRdim : ringKrullDim Γ(C, W) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      hW.isoSpec.hom.homeomorph.isHomeomorph).symm.trans_le
      ((topologicalKrullDim_subspace_le C W).trans hdim)
  have : IsDedekindDomain Γ(C, W) := isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk
    hW (isIntegrallyClosed_stalk_of_smooth g hdim) hRdim
  let : Algebra k (C.residueField z) := (g.residueFieldAlgebraMap z).toAlgebra
  have : Module.Finite k (C.residueField z) := g.finite_residueField_of_isClosed z hz
  let zf : C.finitePoints := ⟨z, C.mem_finitePoints.mpr (Module.finite_of_finite k)⟩
  let p := (hW.primeIdealOf ⟨z, hzW⟩).asIdeal
  have hp0 : p ≠ ⊥ := primeIdealOf_ne_bot_of_isClosed g hW hzW hz
  have : p.IsMaximal := hW.isMaximal_primeIdealOf zf hzW
  have hfin : Finite (Γ(C, W) ⧸ p) := hW.finite_quotient_primeIdealOf zf hzW
  have : IsFractionRing Γ(C, W) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C W hW
  let := C.functionFieldAlgebra k
  have hchar : ringChar C.functionField ≠ 0 :=
    (Algebra.ringChar_eq k C.functionField).symm.trans_ne (CharP.ringChar_ne_zero_of_finite k)
  refine ⟨?_, exists_boundaryStalkRestriction_family U hW F zf hzW hp0⟩
  intro Q _ hQ
  exact ⟨boundaryMonodromy_restriction C U ℓ W F Q,
    placeCompletion Γ(C, W) C.functionField (SeparableClosure C.functionField) p hp0 hfin hchar
      Q hQ⟩

end Langlands.Henniart.Laumon
