import Langlands.GroupScheme.Lie.KernelTargetMaps
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! # Lifting local points and tangent vectors along immersions -/

noncomputable section
namespace Langlands.GroupScheme

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

/-- An immersion admits a lift of a local point if one exists after both an
injective coefficient change and a local coefficient change. For identity
tangent vectors the injective coefficient change alone suffices. -/
def LocalImmersionLiftingStatement : Prop :=
  ∀ {R : CommRingCat.{u}} {N H : GroupScheme (Spec R)} (i : N ⟶ H)
    [IsImmersion i.hom.hom.left] {O K : Type u} [CommRing O] [IsLocalRing O]
    [CommRing K] [Algebra R O] [Algebra R K] (f : O →ₐ[R] K), Function.Injective f →
    (∀ {κ : Type u} [CommRing κ] [IsLocalRing κ] [Algebra R κ]
      (g : O →ₐ[R] κ) [IsLocalHom g.toRingHom] (s : Lie.AffinePoints H O),
      (∃ t : Lie.AffinePoints N K, t ≫ i.hom.hom = Lie.affineMap H f s) →
      (∃ t : Lie.AffinePoints N κ, t ≫ i.hom.hom = Lie.affineMap H g s) →
      ∃ t : Lie.AffinePoints N O, t ≫ i.hom.hom = s) ∧
    (∀ [IsAffineHom N.X.hom] [IsAffineHom H.X.hom] (s : Additive (lieKernel H O)),
      (∃ t : Additive (lieKernel N K),
        Lie.targetMapLinear i K t = lieKernelMapLinear H f s) →
      ∃ t : Additive (lieKernel N O), Lie.targetMapLinear i O t = s)

end Langlands.GroupScheme
