import Langlands.Ngo.Local.SpringerLattice

/-! # The action of the discrete Picard lattice on the reduced Springer fibre -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

/-- Every homomorphism into the local Picard points induces an action on the
reduction compatible with translation on all affine tests. -/
def ReducedLatticeActionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε) (a : DiscParameter K p)
    {Λ : Type u} [CommGroup Λ] (l : Λ →* (c.picard a).obj (CommAlgCat.of K K))
    {M : IndSchemePresentation (affineSpringer p b ε a).toFunctor}
    (R : M.Reduction), Nonempty (c.ReducedLatticeAction a l R)

end Langlands.Ngo.Local
