import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProduct
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability

/-! # Essential square-integrability for quasicuspidal representations of local covers -/

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

/-- On a finite central cover of a positive-rank general linear group, vanishing of the
proper standard Jacquet modules of an irreducible smooth representation implies essential
square-integrability modulo the centre for every Borel Haar measure. -/
def KPQuasicuspidalSquareIntegrabilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ), 0 < r → ∀ (n : ℕ) [NeZero n] (hn : (n : F) ≠ 0)
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection G)),
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ L : SmoothRep.{0, u, v} ℂ G.Extension, L.IsIrreducible →
      IsKPQuasicuspidal G D hn L.representation →
      ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.IsEssentiallySquareIntegrableModuloCenter μ

end Langlands.KazhdanPatterson
