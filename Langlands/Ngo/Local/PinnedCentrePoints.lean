import Langlands.Ngo.CameralComparison
import Langlands.Endoscopy.ConnectedCentreDatum
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Reductive.Semisimple
import Langlands.Ngo.Local.CentralReduction

/-! # Central points of the pinned group in character coordinates -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.HenselianComponents
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum

/-- The integral based datum of the split pinning, with the given lattices. -/
abbrev datumOfPinning {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) : BasedDatum.{u,u,u} := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  exact {
    I := p.rootIndex
    X := characterLattice p.torus
    Y := cocharacterLattice p.torus
    cocharFree := Module.Free.of_equiv p.rootDatum.flip.toPerfPair.symm
    cocharFinite := p.isSplitTorus.finite_cocharacterLattice
    datum := p.rootDatum
    reduced := p.isReduced
    base := p.base }

/-- Central rational points are parametrized by the characters of the integral
quotient by the root span. Their torus coordinates are the pullback of the
parameter along the quotient projection. -/
def PinnedCentrePointsStatement : Prop :=
  ∀ {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) {Z : GroupScheme (Spec (CommRingCat.of K))}
    (z : Z ⟶ G), IsSchemeTheoreticCenter z →
    let D := datumOfPinning p
    ∃ s : (Multiplicative (D.X ⧸ Q D) →* Kˣ) → rationalPoints Z,
      Function.Bijective s ∧ ∀ χ, ∃ t : Lie.AffinePoints p.torus.toGrp K,
        t ≫ p.inclusion.hom.hom = rationalPointEquiv K Z.X (s χ) ≫ z.hom.hom ∧
        ∀ m : characterLattice p.torus,
          SplitCharacterPoint.value m t = χ (.ofAdd ((Q D).mkQ m))

end Langlands.Ngo.Local
