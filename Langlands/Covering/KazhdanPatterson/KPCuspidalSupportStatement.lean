import Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Filtration.ObjectDefinitions

/-! # Cuspidal support of genuine irreducible representations of covers of `GL` -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan–Lapid–Zou, Proposition 5.6, for a cover of `GL_r` by the `n`-th roots of unity
given by any central cocycle with a local splitting topology. Every genuine irreducible smooth
representation embeds into the normalized parabolic induction of an irreducible quasicuspidal
genuine representation of a covered standard Levi, and any two such cuspidal pairs are
associated. For two irreducible quasicuspidal genuine cuspidal pairs, association, equality of
the Jordan–Hölder factors of the induced representations, a common irreducible subquotient,
and a nonzero intertwiner between the induced representations are equivalent. -/
def KPCuspidalSupportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI : TopologicalSpace σ.Extension := D.topology
    (∀ π : KPGenuineSmoothRep.{u, u} σ D.topology ε, π.obj.IsIrreducible →
      ∃ (B : BlockShape r) (ρ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
        ρ.obj.IsIrreducible ∧ IsKPLeviQuasicuspidal σ D hn B ρ.obj.representation ∧
        SmoothRep.IsSubrepresentation π.obj ((kpNormalizedInduction σ D hn ε B).obj ρ).obj ∧
        ∀ (C : BlockShape r) (ρ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C),
          ρ'.obj.IsIrreducible → IsKPLeviQuasicuspidal σ D hn C ρ'.obj.representation →
          SmoothRep.IsSubrepresentation π.obj ((kpNormalizedInduction σ D hn ε C).obj ρ').obj →
          KPCuspidalDataAssociated σ D B C ρ.obj ρ'.obj) ∧
    ∀ (B C : BlockShape r) (ρ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
      (ρ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C),
      ρ.obj.IsIrreducible → IsKPLeviQuasicuspidal σ D hn B ρ.obj.representation →
      ρ'.obj.IsIrreducible → IsKPLeviQuasicuspidal σ D hn C ρ'.obj.representation →
      List.TFAE
        [KPCuspidalDataAssociated σ D B C ρ.obj ρ'.obj,
          HaveSameJordanHolderFactors
            (SmoothRep.toRep.obj ((kpNormalizedInduction σ D hn ε B).obj ρ).obj)
            (SmoothRep.toRep.obj ((kpNormalizedInduction σ D hn ε C).obj ρ').obj),
          ∃ τ : SmoothRep.{0, u, u} ℂ σ.Extension,
            τ.IsIrreducible ∧
              SmoothRep.IsSubquotient τ ((kpNormalizedInduction σ D hn ε B).obj ρ).obj ∧
              SmoothRep.IsSubquotient τ ((kpNormalizedInduction σ D hn ε C).obj ρ').obj,
          ∃ (f : ((kpNormalizedInduction σ D hn ε B).obj ρ).obj ⟶
              ((kpNormalizedInduction σ D hn ε C).obj ρ').obj)
            (x : ((kpNormalizedInduction σ D hn ε B).obj ρ).obj),
            SmoothRep.hom f x ≠ 0]

end Langlands.KazhdanPatterson
