import Langlands.Ngo.ToralTangent
import Langlands.GroupScheme.Torus.SplitCharacterPoint
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Tangent points of a split torus in character coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SplitCharacterPoint

universe u

namespace Langlands.Ngo

namespace ToralTangent

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A]

private theorem value_identity (χ : characterLattice T) :
    value χ (1 : Lie.AffinePoints T.toGrp A) = 1 := by
  rw [value, MonObj.one_comp, map_one]

private theorem value_reduction (χ : characterLattice T)
    (s : Lie.AffinePoints T.toGrp (DualNumber A)) :
    (value χ (Lie.reduction T.toGrp s) : A) = (value χ s : DualNumber A).fst :=
  value_affineMap (TrivSqZeroExt.fstHom k A A) χ s

private theorem value_fst (ξ : lieKernel T.toGrp A) (χ : characterLattice T) :
    (value χ ξ.val : DualNumber A).fst = 1 := by
  have h : Lie.reduction T.toGrp ξ.val = 1 := ξ.property
  rw [← value_reduction, h, value_identity, Units.val_one]

/-- On the reduction kernel multiplication adds the coefficients of ε. -/
private def coefficients (ξ : lieKernel T.toGrp A) : characterLattice T →ₗ[ℤ] A :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun χ => (value χ ξ.val : DualNumber A).snd
    map_zero' := by rw [value_zero]; rfl
    map_add' := by
      intro χ ψ
      rw [value_add, Units.val_mul, TrivSqZeroExt.snd_mul, value_fst, value_fst]
      simp [add_comm] }

private theorem coefficients_bijective (hT : IsSplitTorus T.toGrp) :
    Function.Bijective (coefficients (T := T) (A := A)) := by
  constructor
  · intro ξ ζ h
    apply Subtype.ext
    apply ext_of_isSplitTorus hT
    intro χ
    apply Units.ext
    exact TrivSqZeroExt.ext ((value_fst ξ χ).trans (value_fst ζ χ).symm)
      (LinearMap.congr_fun h χ)
  · intro d
    -- Pull the universal point back along χ ↦ 1 + ε d(χ).
    let u : Multiplicative (characterLattice T) →* (DualNumber A)ˣ :=
      ((splitTorus.infinitesimalUnitAddHom A).comp d.toAddMonoidHom).toMultiplicativeLeft
    let φ := AddMonoidAlgebra.lift k (DualNumber A) (characterLattice T)
      ((Units.coeHom _).comp u)
    let s := Lie.affineMap T.toGrp φ (universalPoint hT)
    have hs (χ : characterLattice T) : (value χ s : DualNumber A) =
        splitTorus.infinitesimalUnit A (d χ) := by
      unfold s
      rw [value_affineMap, value_universalPoint, monomialUnit_val]
      simp [φ, u, splitTorus.infinitesimalUnitAddHom]
    have hred : Lie.reduction T.toGrp s = 1 := by
      apply ext_of_isSplitTorus hT
      intro χ
      apply Units.ext
      rw [value_reduction, hs, value_identity]
      rfl
    refine ⟨⟨s, hred⟩, ?_⟩
    apply LinearMap.ext
    intro χ
    exact congrArg TrivSqZeroExt.snd (hs χ)

private def equiv (hT : IsSplitTorus T.toGrp) (A : Type u) [CommRing A] [Algebra k A] :
    lieKernel T.toGrp A ≃ (toralAlgebra k (characterLattice T) →ₐ[k] A) :=
  ((Equiv.ofBijective coefficients (coefficients_bijective hT)).trans
    (LinearMap.liftBaseChangeEquiv k).toEquiv).trans SymmetricAlgebra.lift

private theorem represents (hT : IsSplitTorus T.toGrp) (ξ : lieKernel T.toGrp A) :
    IsToralTangent ξ (equiv hT A ξ) := by
  intro χ
  change SymmetricAlgebra.lift ((coefficients ξ).liftBaseChange k) (toralLinear k χ) = _
  rw [toralLinear, SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_one_tmul]
  rfl

end ToralTangent

open ToralTangent in
/-- The differentials of all characters give natural coordinates on the split torus Lie functor. -/
theorem toralTangent : ToralTangentStatement.{u} := by
  intro k _ T hT
  refine ⟨equiv hT, fun A _ _ ξ => represents hT ξ, ?_⟩
  intro A B _ _ _ _ f ξ
  apply (represents hT (lieKernelMap T.toGrp f ξ)).unique
  intro χ
  rw [AlgHom.comp_apply, represents hT ξ χ, lieKernelMap_val]
  have h := value_affineMap
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of k) f) χ ξ.val
  exact congrArg TrivSqZeroExt.snd h.symm

end Langlands.Ngo
