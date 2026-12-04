import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Representation.Filtration.ObjectDefinitions
import Langlands.Representation.Category.SmoothCoproducts

/-! # The Weyl filtration of Borel coinvariants of genuine principal series -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Proposition I.2.1, in the normalized Jacquet convention.
    The graded torus representations are indexed by all Weyl elements. At regular
    central character the filtration splits as the direct sum of these representations. -/
def KPPrincipalBorelJacquetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (P : KPPrincipalSeriesCharacter σ D ε),
    letI := D.topology
    let J := ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj (P.principalSeries hn)).obj
    ∀ (g : Equiv.Perm (Fin r) → σ.Extension)
      (hg : ∀ w, projection σ (g w) = permutation r F w),
      let τ (w : Equiv.Perm (Fin r)) := (P.weylTwist (hg w)).torusRepresentation.obj
      (∃ (m : ℕ) (e : Fin m ≃ Equiv.Perm (Fin r))
        (C : ObjectRepFiltration (Rep.of J.representation) m),
        C.HasSimpleFactors ∧
          ∀ i, Nonempty (C.gradedRepresentation i ≅ Rep.of (τ (e i)).representation)) ∧
      (IsKPRegular σ P.centralCharacter → Nonempty (J ≅ SmoothRep.directSum τ))

end Langlands.KazhdanPatterson
