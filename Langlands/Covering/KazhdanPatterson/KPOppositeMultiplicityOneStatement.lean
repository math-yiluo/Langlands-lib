import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Covering.KazhdanPatterson.OppositeCoverParabolic
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Filtration.MultiplicityStatement

/-! # The quotient of the opposite induction and the subrepresentation of the induction -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Lemma 5.8, last assertion, in the form that follows from
Proposition 5.2(5), for a cover of `GL_r` by the `n`-th roots of unity given by any central
cocycle with a local splitting topology. Let `τ` be an irreducible genuine representation of
the covered Levi of a block shape `B` that occurs with multiplicity one in the normalized
Jacquet module of its normalized induction `i(τ)` and with multiplicity one in the normalized
Jacquet module of its normalized induction `ī(τ)` from the opposite parabolic. Then every
irreducible quotient of `ī(τ)` is isomorphic to every irreducible subrepresentation of `i(τ)`. -/
def KPOppositeQuotientSubrepresentationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
    letI := D.topology
    let I := (kpNormalizedInduction σ D hn ε B).obj τ
    let Ibar := (kpOppositeNormalizedInduction σ D hn ε B).obj τ
    τ.obj.IsIrreducible →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj I).obj.obj τ.obj.obj 1 →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj Ibar).obj.obj
      τ.obj.obj 1 →
    ∀ π Z : KPGenuineSmoothRep.{u, u} σ D.topology ε,
      π.obj.IsIrreducible → Z.obj.IsIrreducible →
      π.obj.IsQuotient Ibar.obj → Z.obj.IsSubrepresentation I.obj →
      Nonempty (π ≅ Z)

end Langlands.KazhdanPatterson
