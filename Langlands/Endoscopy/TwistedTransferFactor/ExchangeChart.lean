import Langlands.Endoscopy.TwistedTransferFactor.ChartDiscriminant

/-! # Twisting determinant of a chart for an exchange -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer
universe u

/-- An idempotent equivariant for conjugation whose conjugate by the
involution gives the complementary factor. -/
def Exchange.IsProjection {S : Scheme.{u}} {G : GroupScheme S} (α : G ≅ G) (r : G ⟶ G) : Prop :=
  α.hom ≫ α.hom = 𝟙 G ∧ r ≫ r = r ∧
  (∀ (U : Over S) (x y : U ⟶ G.X),
    (x * y * x⁻¹) ≫ r.hom.hom = x * (y ≫ r.hom.hom) * x⁻¹) ∧
  ∀ (U : Over S) (x : U ⟶ G.X),
    ((x ≫ r.hom.hom) ≫ α.hom.hom.hom) * ((x ≫ α.hom.hom.hom) ≫ r.hom.hom) =
      x ≫ α.hom.hom.hom

/-- At a regular chart point the moving torus determinant for an exchange
is the power of two indexed by the fixed dimension in the full Lie algebra. -/
def ExchangeChartStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {G H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ) (t : rationalPoints N.P.torus.toGrp)
    (_m : RegularModel α (N.sourceT t * N.e)) (r : G ⟶ G),
    Exchange.IsProjection α r →
    N.twistDet = 2 ^ Module.finrank K
      (LinearMap.ker (LinearMap.id - adjointDifferential α (N.sourceT t * N.e)))

end Langlands.Endoscopy.TwistedTransferFactor
