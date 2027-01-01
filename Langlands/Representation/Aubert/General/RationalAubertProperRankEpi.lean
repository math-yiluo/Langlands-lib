import Langlands.Representation.Aubert.Twisted.RankFaceIso

/-! # A natural epimorphism from the Aubert square on each proper rank -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme

/-- On each finite-length rank strictly below the number of simple roots,
the square of the assembled Aubert functor admits a natural map to the
identity whose components are epimorphisms of smooth representations. -/
def RationalAubertProperRankEpiStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [LinearOrder (SimpleRoot i ν)] [Fintype (SimpleRoot i ν)]
    (t : ℕ) (_ : t < Fintype.card (SimpleRoot i ν)),
    let j := (rationalFiniteRank.{u,v} hG i ν hi hν t).ι
    let D := rationalAubertFunctor.{u,v} hG i ν hi hν
    ∃ f : j ⋙ D ⋙ D ⟶ j, ∀ X, Epi (f.app X)

end Langlands.Aubert.General.RationalPointFamily
