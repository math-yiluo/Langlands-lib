import Langlands.Shimura.Unitary.HarrisUnitaryCompactAverage
import Langlands.Shimura.Unitary.HarrisUnitarySmoothProjection
import Langlands.Shimura.Unitary.HarrisUnitaryConstituentDensityStatement

/-! # Density of the compact-finite smooth constituent: proof

For a closed subspace `H` of a square-integrable realization of `Δ \ G¹` that is invariant under
right translation, the classes of the compact-finite smooth functions whose class lies in `H` are
dense in `H` (`harrisUnitaryConstituentDense`). The classes of smooth functions with class in `H`
are dense in `H` (orthogonal projection onto `H` preserves smooth classes), and each of them is a
limit of compact averages against weights with finite-dimensional left-translation span, which are
compact-finite and stay in `H`. See `HarrisUnitaryConstituentDensityProof.md`. -/

noncomputable section

open MeasureTheory Function Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

section Density

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "Kc" => harrisUnitaryCompact n I d

local instance harrisUnitaryConstituentDensityProofCompactSpace :
    CompactSpace (harrisUnitaryCompact n I d) := compactSpace_harrisUnitaryCompact n I d
local instance harrisUnitaryConstituentDensityProofCompactMeasurableSpace :
    MeasurableSpace (harrisUnitaryCompact n I d) := borel _
local instance harrisUnitaryConstituentDensityProofCompactBorelSpace :
    BorelSpace (harrisUnitaryCompact n I d) := ⟨rfl⟩

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ

local instance harrisUnitaryConstituentDensityProofSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) := Submodule.addCommGroup _

variable [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)]

/-- **Smooth classes are dense in a closed invariant subspace**: every element of `H` is a limit
of classes of smooth functions whose class lies in `H`. Smooth classes are dense in `L²`, and the
orthogonal projection onto `H` maps the class of a smooth function to the class of a smooth
function (`harrisUnitarySmoothProjection_preservesSmooth`). -/
theorem mem_closure_harrisUnitarySmooth_of_mem (hn : 1 < n) (L : HarrisUnitaryQuotientL2 n I d Δ)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) {x : Lp ℂ 2 L.measure} (hx : x ∈ H) :
    x ∈ closure (L.smoothEmbedding '' {F : S∞ | L.smoothEmbedding F ∈ H}) := by
  have : CompleteSpace H := hHc.completeSpace_coe
  have hxd : x ∈ closure (Set.range L.smoothEmbedding) := by
    rw [(dense_range_harrisUnitaryQuotientL2_smoothEmbedding Δ L).closure_eq]
    exact Set.mem_univ x
  rw [← Submodule.starProjection_eq_self_iff.2 hx]
  refine map_mem_closure (H.starProjection).continuous hxd ?_
  rintro _ ⟨F, rfl⟩
  obtain ⟨h, hh, horth⟩ :=
    harrisUnitarySmoothProjection_preservesSmooth n I d hn Δ ‹_› ‹_› L H hHc hHi F
  exact ⟨h, hh, (Submodule.eq_starProjection_of_mem_orthogonal hh horth).symm⟩

/-- **Compact-finite approximation of smooth classes**: the class of a smooth function lying in a
closed invariant subspace `H` is a limit of classes of elements of the constituent
`harrisUnitaryConstituent L H`, namely of its compact averages against weights with
finite-dimensional left-translation span. -/
theorem mem_closure_harrisUnitaryConstituent_of_smooth (L : HarrisUnitaryQuotientL2 n I d Δ)
    {H : Submodule ℂ (Lp ℂ 2 L.measure)} (hHc : IsClosed (H : Set (Lp ℂ 2 L.measure)))
    (hHi : ∀ g f, f ∈ H → L.rightAction g f ∈ H) (ν : Measure Kc) [IsFiniteMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] {F : S∞} (hF : L.smoothEmbedding F ∈ H) :
    L.smoothEmbedding F ∈
      closure (L.smoothEmbedding '' (harrisUnitaryConstituent L H : Set S∞)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, hnear⟩ :=
    exists_finiteWeight_harrisUnitaryCompact_average_near Δ L ν (L.smoothEmbedding F) hε
  have hclass := smoothEmbedding_harrisUnitarySmoothCompactAverage Δ L ν F a
  refine ⟨L.smoothEmbedding (harrisUnitarySmoothCompactAverage Δ ν F a),
    ⟨harrisUnitarySmoothCompactAverage Δ ν F a, mem_harrisUnitaryConstituent.2 ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rw [hclass]
    exact integral_harrisUnitaryCompact_rightAction_mem Δ L hHc hHi ν a hF
  · exact isFiniteVector_harrisUnitarySmoothCompactAverage Δ ν F ha
  · rw [dist_comm, dist_eq_norm, hclass]
    exact hnear

end Density

/-- **Density of the compact-finite smooth constituent** (Wallach, *Real reductive groups I*,
§3.3.5): for a closed subspace `H` of a square-integrable realization that is invariant under
right translation, the classes of the compact-finite smooth functions whose class lies in `H`
are dense in `H`. -/
theorem harrisUnitaryConstituentDense (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I) :
    HarrisUnitaryConstituentDenseStatement n I d := by
  intro hn Δ _ _ L H hHc hHi x hx
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Submodule.map_coe]
  refine closure_minimal ?_ isClosed_closure (mem_closure_harrisUnitarySmooth_of_mem Δ hn L hHc hHi hx)
  rintro _ ⟨F, hF, rfl⟩
  let _ : CompactSpace (harrisUnitaryCompact n I d) := compactSpace_harrisUnitaryCompact n I d
  let _ : MeasurableSpace (harrisUnitaryCompact n I d) := borel _
  have : BorelSpace (harrisUnitaryCompact n I d) := ⟨rfl⟩
  exact mem_closure_harrisUnitaryConstituent_of_smooth Δ L hHc hHi Measure.haar hF

end Langlands.Shimura
