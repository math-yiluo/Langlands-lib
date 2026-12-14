import Langlands.Covering.KazhdanPatterson.KPPositiveTraceDecay
import Langlands.Covering.KazhdanPatterson.KPTemperedSpectra
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiency
import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityProof
import Langlands.Representation.Jacquet.CompressionLocalization

/-! # Square integrability from decay of positive Jacquet trace sums -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Module.End
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

section Fixed

variable {G : Type} [Group G] [TopologicalSpace G] {ι : Type}

/-- The central endomorphism at a fixed open level. -/
def kpFixedCentralEnd (A : SmoothRep.{0, 0, 0} ℂ G) (z : Subgroup.center G)
    (K : OpenSubgroup G) : Module.End ℂ (fixedVectors A.representation K.toSubgroup) :=
  (centralFixedVectorsEquiv A.representation K.toSubgroup z.val
    (fun x => (Subgroup.mem_center_iff.mp z.property x).symm)).toLinearMap

/-- At arbitrarily small levels a finite positive combination containing the
specified index has decaying power traces. The indices and weights can vary
with the level. -/
def HasPositiveFixedTraceDecay (A : ι → SmoothRep.{0, 0, 0} ℂ G)
    (z : Subgroup.center G) (i : ι) : Prop :=
  ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, L ≤ K ∧
    ∃ (s : Finset ι) (_ : i ∈ s) (m : s → ℝ), (∀ j, 0 < m j) ∧
      Tendsto (fun k : ℕ => ∑ j : s, (m j : ℂ) *
        LinearMap.trace ℂ _ (kpFixedCentralEnd (A j.val) z L ^ k)) atTop (𝓝 0)

set_option maxHeartbeats 800000 in
theorem HasPositiveFixedTraceDecay.strict {A : ι → SmoothRep.{0, 0, 0} ℂ G}
    {z : Subgroup.center G} {i : ι} (h : HasPositiveFixedTraceDecay A z i)
    (ha : ∀ j, (A j).IsAdmissible) : HasStrictLocalSpectrum ((A i).representation z.val) := by
  apply TemperedSummand.strict_of_eigenvalues z (ha i)
  intro t ht
  obtain ⟨x, hx⟩ := ht.exists_hasEigenvector
  obtain ⟨K, hK⟩ := (A i).isSmooth x
  obtain ⟨L, hLK, s, hi, m, hm, hd⟩ := h K
  let W (j : s) := fixedVectors (A j.val).representation L.toSubgroup
  have : ∀ j : s, FiniteDimensional ℂ (W j) := fun j => (ha j.val).2 L
  have hL : x ∈ fixedVectors (A i).representation L.toSubgroup := by
    rw [fixedVectors, Representation.mem_invariants] at hK ⊢
    exact fun l => hK ⟨l.val, hLK l.property⟩
  refine kpPositiveTraceDecay (ι := ↥s) (V := fun j : s => W j) (fun j : s => kpFixedCentralEnd (A j.val) z L)
    m hm hd ⟨i, hi⟩ t ?_
  exact hasEigenvalue_of_hasEigenvector (x := ⟨x, hL⟩)
    ⟨mem_eigenspace_iff.mpr (Subtype.ext hx.apply_eq_smul), fun he => hx.2 (congrArg Subtype.val he)⟩

end Fixed

/-- Only maximal standard parabolics and the first block uniformizer powers
are needed for the square-integrability conclusion. -/
def KPJacquetTraceDecayStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) (_hr : 0 < r) (hn : (n : F) ≠ 0)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ι : Type) (π : ι → KPGenuineSmoothRep.{0, 0} σ D.topology ε) (i : ι),
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [Measure.IsHaarMeasure μ],
      (∀ j, (π j).obj.IsAdmissible) →
      Nonempty (UnitaryCentralCharacter (π i).obj.representation) →
      (∀ l : Fin (r - 1), let B := kpMaximalJacquetShape r l
        HasPositiveFixedTraceDecay (fun j => ((kpNormalizedJacquet σ D hn ε B).obj (π j)).obj)
          ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩ i) →
      (π i).obj.IsSquareIntegrableModuloCenter μ

theorem kpJacquetTraceDecay : KPJacquetTraceDecayStatement := by
  intro F _ _ _ _ r n hr hn σ D ε ι π i
  let := D.topology
  let := D.isTopologicalGroup
  let : MeasurableSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := borel _
  have : BorelSpace (σ.Extension ⧸ Subgroup.center σ.Extension) := ⟨rfl⟩
  intro Q μ _ ha hu h
  apply kpCasselmanSufficiency F r n hr hn σ D ε (π i) μ hu
  intro l
  apply (h l).strict
  exact fun j => kpJacquetAdmissibility F r n σ D hn (kpMaximalJacquetShape r l) (π j).obj (ha j)

end Langlands.KazhdanPatterson
