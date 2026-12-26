import Langlands.GroupScheme.IntegralModel.LieSections
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.Lie.RelativeVectorAffineProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Tangent coordinates of the Lie sections in the unit test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
universe u

section
variable {R : Type u} [CommRing R] {G : GroupScheme (Spec (CommRingCat.of R))}
  [IsAffineHom G.X.hom] (V : RelativeVector G)

/-- Realize a dual-number tangent vector as a section of the given relative
Lie scheme over the identity test. -/
def lieSectionEquiv : Additive (lieKernel G R) ≃ RationalPoint R V.X :=
  let e := ((relativeVectorAffine.2 G).2 V).choose
  (vectorPoints G R).trans ((Iso.homCongr (Iso.refl _) e).trans (rationalPointEquiv R V.X).symm)

end

/-- In these coordinates the section action is the adjoint action. Restriction
along a model is its tangent map and hence has precisely the Lie lattice as image. -/
def LieSectionCoordinatesStatement : Prop :=
  (∀ (R : Type u) [CommRing R] (G : GroupScheme (Spec (CommRingCat.of R))) [IsAffineHom G.X.hom]
    (V : RelativeVector G) (g : rationalPoints G) (x : Additive (lieKernel G R)),
    V.adjointAction.act g (lieSectionEquiv V x) =
      lieSectionEquiv V (G.adjoint R (AffineWeil.sectionsCoeffEquiv R G g) x)) ∧
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (M : IntegralModel R K G) (V : RelativeVector M.group) (W : RelativeVector G),
    (∀ x : M.LieModule, M.liePointMap V W (lieSectionEquiv V x) =
      lieSectionEquiv W (GenericLie.equiv R G (M.lieMap x))) ∧
    ∀ x : Additive (lieKernel G K), lieSectionEquiv W x ∈ M.integralLiePoints V W ↔
      (GenericLie.equiv R G).symm x ∈ M.lieLattice

end Langlands.Ngo
