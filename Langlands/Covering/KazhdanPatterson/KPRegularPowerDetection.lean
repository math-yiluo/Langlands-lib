import Langlands.Covering.KazhdanPatterson.KPFiniteIndexDetection
import Langlands.Covering.KazhdanPatterson.KPProductCharacterDetection
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.BlockCoverPowerCoordinates
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.BaseChange.RegularSetOpenConull

/-! # Detecting characters at regular powers in the block covers -/

noncomputable section

namespace Langlands.KazhdanPatterson.ProductDetection

open MeasureTheory Filter _root_.Topology HarmonicAnalysis JacquetLanglands
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}

theorem ae_regular (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.locallyCompactSpace
    letI := borel σ.Extension
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ᵐ g ∂(Measure.haar : Measure σ.Extension), IsRegularSemisimple (projection σ g) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.locallyCompactSpace
  have := D.t2Space
  let := borel σ.Extension
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let := borel (GeneralLinear r F)
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let μ : Measure σ.Extension := Measure.haar
  let ν := μ.map (projection σ)
  have : ν.IsHaarMeasure := Measure.isHaarMeasure_map μ (projection σ)
    D.continuous_projection (projection_surjective σ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  exact ae_of_ae_map D.continuous_projection.measurable.aemeasurable
    (ae_iff.mpr ((BaseChange.regularSemisimpleOpenConull F r).2 ν))

/-- The factorwise density hypothesis on a single positive-rank block follows
from local integrability and the conullity of the regular locus. -/
theorem densities [CharZero F] [NeZero n] (h : KPCharacterLocalIntegrabilityStatement)
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let σ := (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.locallyCompactSpace
    haveI := D.t2Space
    haveI := D.totallyDisconnectedSpace
    HasCharacterDensitiesOn σ.Extension {g | IsRegularSemisimple (projection σ g)} := by
  intro σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := D.locallyCompactSpace
  have := D.t2Space
  have := D.totallyDisconnectedSpace
  let := borel σ.Extension
  have : BorelSpace σ.Extension := ⟨rfl⟩
  refine ⟨ae_regular σ D hn, ?_⟩
  intro V _ _ ρ ha hi
  obtain ⟨θ, ht, hv, -⟩ := h F n hζ hn hA H hH r hr c hc ψ hψ D V ρ ha hi
  exact ⟨θ, (ht Measure.haar).1, (ht Measure.haar).2, hv⟩

variable (B : BlockShape r) (σ : ∀ i, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (D : ∀ i, LocalSplitData (projection (σ i)))

/-- Tuples in the product of covers whose projections are regular semisimple
and are powers in the linear blocks. -/
def regularPowerTuples : Set (∀ i, (σ i).Extension) :=
  {g | ∀ i, IsRegularSemisimple (projection (σ i) (g i)) ∧
    ∃ x : GeneralLinear (B.size i) F, x ^ n = projection (σ i) (g i)}


include D in
theorem detects_regularPowerTuples [NeZero n] (hn : (n : F) ≠ 0) (hB : 0 < B.length) :
    letI : ∀ i, TopologicalSpace (σ i).Extension := fun i => (D i).topology
    haveI : ∀ i, IsTopologicalGroup (σ i).Extension := fun i => (D i).isTopologicalGroup
    haveI : ∀ i, LocallyCompactSpace (σ i).Extension := fun i => (D i).locallyCompactSpace
    haveI : ∀ i, T2Space (σ i).Extension := fun i => (D i).t2Space
    haveI : ∀ i, TotallyDisconnectedSpace (σ i).Extension := fun i => (D i).totallyDisconnectedSpace
    (∀ i, HasCharacterDensitiesOn (σ i).Extension {g | IsRegularSemisimple (projection (σ i) g)}) →
    DetectsNearOne (∀ i, (σ i).Extension) (regularPowerTuples B σ) := by
  let : ∀ i, TopologicalSpace (σ i).Extension := fun i => (D i).topology
  have : ∀ i, IsTopologicalGroup (σ i).Extension := fun i => (D i).isTopologicalGroup
  have : ∀ i, LocallyCompactSpace (σ i).Extension := fun i => (D i).locallyCompactSpace
  have : ∀ i, T2Space (σ i).Extension := fun i => (D i).t2Space
  have : ∀ i, TotallyDisconnectedSpace (σ i).Extension := fun i => (D i).totallyDisconnectedSpace
  have : ∀ i, SecondCountableTopology (σ i).Extension := fun i =>
    localSplit_secondCountableTopology (σ i) (D i)
  intro hd J ha hl hJ U hU
  rw [nhds_pi] at hU
  obtain ⟨I, -, W, hw, hsub⟩ := Filter.mem_pi.mp hU
  let A (i : Fin B.length) := projection (σ i) ⁻¹' Set.range (fun x : GeneralLinear (B.size i) F => x ^ n)
  have hA (i : Fin B.length) : A i ∈ 𝓝 1 := by
    apply (D i).continuous_projection.continuousAt.preimage_mem_nhds
    rw [map_one, ← show Filter.map (fun x : GeneralLinear (B.size i) F => x ^ n) (𝓝 1) = 𝓝 1 from
      localFieldPowerMapOpenAtOne_generalLinear n hn (B.size i)]
    exact Filter.range_mem_map
  obtain ⟨x, a, hx, hne, hv⟩ := exists_product_character (fun i => (σ i).Extension) hB _ hd
    (fun i => W i ∩ A i) (fun i => inter_mem (hw i) (hA i)) J ha hl hJ
  exact ⟨x, ⟨fun i => ⟨(hx i).1, (hx i).2.2⟩, hsub fun i _ => (hx i).2.1⟩, a, hne, hv⟩

end Langlands.KazhdanPatterson.ProductDetection
