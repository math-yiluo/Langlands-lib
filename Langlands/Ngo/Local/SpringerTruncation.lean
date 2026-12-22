import Langlands.Ngo.Local.SpringerTruncationCriterion

/-! # A single stage for Springer points modulo the component lattice -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

/-- For a generically regular semisimple parameter the centralizer bounds
loop representatives after passage to a subsequence. One finite type stage
then covers the geometric Springer points up to any lift of the component
lattice. -/
def SpringerTruncationStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    (c.family a).HasBoundedTranslates (K := K) ∧
    ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor), M.FiniteType →
    ∀ (Λ : Type u) [CommGroup Λ] (l : Λ →* (c.picard a).obj (CommAlgCat.of K K)),
      c.IsComponentLift a l P →
      c.HasSpringerTruncation a l M

end Langlands.Ngo.Local
