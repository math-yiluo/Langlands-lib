import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.LeftHaarSquareIntegrableUnitarity

/-! # Unitarizability from the covered Casselman test -/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open Aubert.General Plancherel
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- For an irreducible admissible genuine representation with unitary central
character, covered Casselman sufficiency turns the maximal spectral tests
into unitarizability. Only left Haar measure on the central quotient is needed. -/
theorem kpIsUnitarizable_of_strictMaximalJacquetSpectra
    (hCass : KPCasselmanSufficiencyStatement.{u, v}) (hr : 0 < r)
    (π : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      π.obj.IsIrreducible → π.obj.IsAdmissible →
      Nonempty (UnitaryCentralCharacter π.obj.representation) →
      HasStrictKPMaximalJacquetSpectra σ D hn ε π → IsUnitarizable π.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro Q μ _ hirr hadm hc hnorm
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hcof : CompactOpenCofinal σ.Extension := by
    intro K
    obtain ⟨L, hL, hLK⟩ := compactOpenSubgroupBasis σ.Extension (K : Set σ.Extension) K.mem_nhds_one
    exact ⟨L, hL, hLK⟩
  obtain ⟨c, hsq⟩ := hCass F r n hr hn σ D ε π μ hc hnorm
  have hsq' : IsSquareIntegrableModCentralSubgroup (Subgroup.center σ.Extension) le_rfl
      π.obj.representation μ := by
    refine ⟨hadm, c, fun ℓ x => ?_⟩
    have he : centralSubgroupCoefficientNorm (Subgroup.center σ.Extension) le_rfl c ℓ.val x =
        c.coefficientNorm ℓ.val x := by
      funext y
      induction y using Quotient.inductionOn
      rfl
    rw [he]
    exact hsq ℓ x
  exact HarishChandraSchwartz.isUnitarizable_of_irreducible_isSquareIntegrable_leftHaar
    (Subgroup.center σ.Extension) le_rfl μ hcof hsq' hirr

end Langlands.KazhdanPatterson
