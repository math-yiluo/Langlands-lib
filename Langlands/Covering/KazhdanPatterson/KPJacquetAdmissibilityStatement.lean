import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors

/-! # Admissibility of Jacquet modules on the locally split cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u v

/-- Jacquet's admissibility theorem as used in Kazhdan–Patterson §I.2,
    for the normalized Jacquet module on each actual covered standard Levi. -/
def KPJacquetAdmissibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r),
    letI := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : NonarchimedeanGroup (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    let T := kpParabolicTriple σ D hn B
    ∀ A : SmoothRep.{0, u, v} ℂ σ.Extension, A.IsAdmissible →
      ((trivialRadicalCharacter T).normalizedLocalizationFunctor.obj A).IsAdmissible

end Langlands.KazhdanPatterson
