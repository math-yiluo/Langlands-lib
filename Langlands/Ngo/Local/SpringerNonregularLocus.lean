import Langlands.Ngo.Local.SpringerLattice
import Langlands.Ngo.Local.NonregularDimension

/-! # The nonregular locus on a reduced Springer quotient -/

universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- The regular open descends to a surjective étale target when its fibres
on geometric ground points lie in Picard orbits. Its reduced closed complement
has the dimension measured by monic integral nonregular families. -/
def SpringerNonregularLocusStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p,
    let i := (springerDatum p b ε a).regularInclusion
    let S := Spec (CommRingCat.of K)
    let A₀ := CommAlgCat.of K K
    let T := algSpec (CommRingCat.of K)
    ∀ (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor)
      (R : M.Reduction) (Y : Over S) (π : R.X ⟶ Y), Etale π.left → Surjective π.left →
      (∀ x y : T.obj (op A₀) ⟶ R.X, x ≫ π = y ≫ π →
        ∃ g : (c.picard a).obj A₀,
          ((c.action a).action A₀).smul g (R.points A₀ x) = R.points A₀ y) →
      ∃ (Z : Over S) (j : Z ⟶ Y), IsReduced Z.left ∧ IsClosedImmersion j.left ∧
        (∀ (A : CommAlgCat.{u} K) (x : T.obj (op A) ⟶ R.X),
          R.points A x ∈ Set.range (i.app A) ↔ Set.range (x ≫ π).left ⊆ (Set.range j.left)ᶜ) ∧
        topologicalKrullDim Z.left = complementDimension (K := K) i

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.SpringerNonregularLocusStatement
#print Langlands.Ngo.Local.SpringerNonregularLocusStatement
