import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Representation.Category.Subquotients

/-! # Borel Jacquet detection of morphisms to a genuine principal series -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Lemma I.2.7, with normalized Borel Jacquet modules.
    An admissible smooth representation admits a nonzero map to the principal
    series exactly when its Borel Jacquet module contains the genuine inducing
    torus representation. -/
def KPPrincipalBorelAdjunctionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (P : KPPrincipalSeriesCharacter σ D ε),
    letI := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    ∀ W : SmoothRep.{0, u, u} ℂ σ.Extension, W.IsAdmissible →
      let T := kpParabolicTriple σ D hn (BlockShape.singletons r)
      let J := (trivialRadicalCharacter T).normalizedLocalizationFunctor.obj W
      (P.torusRepresentation.obj.IsSubrepresentation J) ↔
        ∃ f : W ⟶ (P.principalSeries hn).obj, f ≠ 0

end Langlands.KazhdanPatterson
