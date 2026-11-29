import Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusStatement
import Langlands.GroupScheme.Rational.CentralSimpleNormOneCocycle
import Langlands.GroupScheme.SimplyConnected.InnerTypeANormOneProof
import Langlands.GroupScheme.SimplyConnected.TypeARankOneOrbit
import Langlands.GroupScheme.SimplyConnected.OuterTypeAQuadraticExtension
import Langlands.GroupScheme.SplitUnipotentTorsor.VectorRetract

/-! # A criterion for the vanishing of cocycles of simply connected groups of type `A_4`

This module proves `TypeAFourCocycleVanishingCriterionStatement`: over an infinite field
without extensions of degree `2`, on which the reduced norm of every central simple algebra of
degree `5` is surjective, every simply connected absolutely almost-simple group of type `A_4`
has trivial cocycles on finite Galois covers.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Over an infinite field `F` without extensions of degree `2`, on which the reduced norm
`(F ⊗ A)ˣ → Fˣ` of every central simple algebra `A` of degree `5` is surjective, simply
connected absolutely almost-simple groups of type `A_4` have trivial cocycles on every finite
Galois cover. -/
def TypeAFourCocycleVanishingCriterionStatement : Prop :=
  ∀ (F : Type u) [Field F] [Infinite F],
    (∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      Module.finrank F E ≠ 2) →
    (∀ (A : Type u) [Ring A] [Algebra F A] [FiniteDimensional F A]
      [Algebra.IsCentral F A] [IsSimpleRing A], Langlands.CentralSimple.reducedDegree F A = 5 →
        Function.Surjective (Langlands.CentralSimple.reducedNormUnits F A F)) →
    TypeAFourCocycleVanishing F

/-- Proof of `TypeAFourCocycleVanishingCriterionStatement`: the star action is trivial, so
the group is the norm-one group of a central simple algebra of degree `5`, whose cocycles
are trivial when the reduced norm is surjective. -/
theorem typeAFourCocycleVanishingCriterion :
    TypeAFourCocycleVanishingCriterionStatement.{u} := by
  intro F _ _ hquad hnrd H _ _ d e hsc habs hA M _ _ _ _ ζ
  have hstar : d.StarIsTrivial := by
    by_contra hnot
    have hpair := d.starImagePair_of_A e hA hnot
    have h2 := hpair.finrank_starField
    have : FiniteDimensional F d.starField := Module.finite_of_finrank_eq_succ h2
    exact hquad d.starField h2
  have hinner : d.HasInnerTypeA 4 := ⟨by norm_num, ⟨e, hA⟩, hstar⟩
  obtain ⟨A, _, _, _, _, _, hdeg, ⟨φ⟩⟩ := innerTypeANormOne F H d 4 hsc habs hinner
  refine Cocycle.IsTrivial.of_map_retract φ.hom φ.inv φ.hom_inv_id ?_
  obtain ⟨b, a, hb, hba⟩ := CentralSimpleUnits.exists_cocycle_primitive (ζ.map φ.hom)
  obtain ⟨w, hw⟩ := hnrd A hdeg a
  obtain ⟨r, hr⟩ :=
    (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (CommAlgCat.of F F)).surjective w
  refine CentralSimpleUnits.isTrivial_of_primitive_norm _ b r hb ?_
  rw [hba, ← hw, ← hr]
  rfl

end Langlands.GroupScheme
