import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm
import Langlands.GroupScheme.Torus.HomKernelDiagonalizable

/-! # The reflection criterion for Weyl compatibility of a norm chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
universe u

private local instance {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (P : SplitPinning G) : Mono P.inclusion.hom.hom.left :=
  P.isMaximalTorus.2.1.mono

namespace PinnedWeyl
variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (P : SplitPinning G) (Q : SplitPinning H) (a : P.Iso P)
  (f : characterLattice Q.torus →+ characterLattice P.torus)

/-- Each target reflection acts on the image of the character map through a
source Weyl element commuting with the pinned permutation of the roots. -/
def LiftsReflections : Prop :=
  ∀ j : Q.rootIndex, ∃ v : P.rootDatum.weylGroup,
    Commute a.indexEquiv v.val.indexEquiv ∧
    ∀ χ, v.val.weightEquiv (f χ) = f (Q.rootDatum.reflection j χ)

/-- The whole target Weyl group acts through fixed normalizer representatives. -/
def LiftsWeyl : Prop :=
  ∀ w : Q.rootDatum.weylGroup, ∃ n : normalizerPoints P.inclusion,
    rationalPoints.map a.groupIso.hom n.val = n.val ∧
    ∀ χ, weylAction P.inclusion n (f χ) = f (w.val.weightEquiv χ)

end PinnedWeyl
open PinnedWeyl

/-- The invariant Weyl group admits fixed representatives. Testing on target
reflections suffices for the pointwise Weyl condition of simultaneous transfer. -/
def PinnedWeylStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom],
    (∀ (P : SplitPinning G) (a : P.Iso P) (v : P.rootDatum.weylGroup),
      Commute a.indexEquiv v.val.indexEquiv → ∃ n : normalizerPoints P.inclusion,
        rationalPoints.map a.groupIso.hom n.val = n.val ∧
        weylAction P.inclusion n = v.val.weightEquiv) ∧
    (∀ (P : SplitPinning G) (Q : SplitPinning H) (a : P.Iso P)
      (f : characterLattice Q.torus →+ characterLattice P.torus),
      LiftsReflections P Q a f → LiftsWeyl P Q a f) ∧
    ∀ {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ),
      LiftsReflections N.P N.Q N.a (characterLattice.comapHom (CommGroupScheme.groupHom N.ξ)) →
        N.WeylCompatibility

end Langlands.Endoscopy.MW
