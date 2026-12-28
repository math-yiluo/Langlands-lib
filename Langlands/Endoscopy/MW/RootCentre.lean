import Langlands.Endoscopy.MW.CentralFibre
import Langlands.GroupScheme.Torus.HomKernelDiagonalizable

/-! # Central restriction of the endoscopic torus map -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
universe u

namespace RootCentre
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (P : SplitPinning G) (Q : SplitPinning H) (f : P.torus.toGrp ⟶ Q.torus.toGrp)

/-- The integral root lattice condition implied by the orbit sums of I.1.6. -/
def PullsRoots : Prop :=
  ∀ χ ∈ roots Q.inclusion,
    characterLattice.comapHom f χ ∈ Submodule.span ℤ (roots P.inclusion)

/-- Restriction of the torus map on geometric points, including all
components of the centre. -/
def Restriction (ξ : Subgroup.center (rationalPoints G) →* Subgroup.center (rationalPoints H)) : Prop :=
  ∀ (z : Subgroup.center (rationalPoints G)) (t : rationalPoints P.torus.toGrp),
    rationalPoints.map P.inclusion t = z.val →
    (ξ z).val = rationalPoints.map Q.inclusion (rationalPoints.map f t)

end RootCentre
open RootCentre

/-- An integral pullback of roots into the source root lattice maps the full
functorial centre into the target centre. Over an algebraically closed field
this also gives a unique homomorphism of abstract point group centres. -/
def RootCentreStatement : Prop :=
  ∀ {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (P : SplitPinning G) (Q : SplitPinning H) (f : P.torus.toGrp ⟶ Q.torus.toGrp),
    PullsRoots P Q f →
    (∀ (U : Over (Spec (CommRingCat.of k))) (t : U ⟶ P.torus.X),
      t ≫ P.inclusion.hom.hom ∈ (center G).carrier U →
      (t ≫ f.hom.hom) ≫ Q.inclusion.hom.hom ∈ (center H).carrier U) ∧
    ∀ [IsAlgClosed k] [LocallyOfFiniteType G.X.hom],
      (∀ z : Subgroup.center (rationalPoints G), ∃! t, rationalPoints.map P.inclusion t = z.val) ∧
      ∃! ξ, Restriction P Q f ξ

end Langlands.Endoscopy.MW
