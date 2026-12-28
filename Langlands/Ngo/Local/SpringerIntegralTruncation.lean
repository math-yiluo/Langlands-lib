import Langlands.Ngo.Local.SpringerLattice
import Langlands.Ngo.Local.NonregularDimension

/-! # A single Springer truncation for integral families and dimensions -/

universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2200000 in
/-- Every integral affine family admits a single lattice translate into the
same fixed stage. From that stage on, both dimensions are detected there. -/
def SpringerIntegralTruncationStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let F := (affineSpringer p b ε a).toFunctor
    let i := (springerDatum p b ε a).regularInclusion
    ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (M : IndSchemePresentation F), P.FiniteType → M.Projective →
      ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
        (l : Λ →* (c.picard a).obj (CommAlgCat.of K K)), c.IsComponentLift a l P →
        (∀ R : M.Reduction, topologicalKrullDim R.X.left = M.dim ∧
          ∀ (Y : Scheme.{u}) (π : R.X.left ⟶ Y), Etale π → Surjective π →
            topologicalKrullDim Y = M.dim) ∧
        ∃ d : ℕ, ∀ n ≥ d,
          (∀ (A : CommAlgCat.{u} K) [IsDomain A] (x : F.obj A),
            let f : CommAlgCat.of K K ⟶ A := CommAlgCat.ofHom (Algebra.ofId K A)
            ∃ j : Λ, ((c.action a).action A).smul ((c.picard a).map f (l j)) x ∈
              Set.range (M.points n A)) ∧
          topologicalKrullDim (M.X n).left = M.dim ∧
          complementDimension (K := K) i =
            ⨆ (A : CommAlgCat.{u} K) (_ : IsDomain A) (x : F.obj A)
              (_ : x ∈ Set.range (M.points n A))
              (_ : IndSchemePresentation.IsMonicFamily (k := CommRingCat.of K) (F := F) x)
              (_ : ∀ (B : CommAlgCat.{u} K) [Nontrivial B] (f : A ⟶ B),
                F.map f x ∉ Set.range (i.app B)), ringKrullDim A

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.SpringerIntegralTruncationStatement
#print Langlands.Ngo.Local.SpringerIntegralTruncationStatement
