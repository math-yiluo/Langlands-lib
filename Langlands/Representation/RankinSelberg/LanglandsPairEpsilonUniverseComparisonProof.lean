import Langlands.Representation.RankinSelberg.LanglandsPairEpsilonUniverseComparisonStatement
import Langlands.Representation.RankinSelberg.LanglandsFactorDescent
import Langlands.Representation.Classification.LanglandsDatumRealization
import Langlands.Representation.Classification.Segments

/-!
# Carrier-universe comparison for nongeneric pair epsilon factors: proof

The epsilon factor of a pair through square-integrable Langlands data depends only
on the isomorphism classes of the blocks. Saturated data presenting `π` are
realized with blocks in the smaller universe by
`padicIrreducibleSmoothSmallRealization`, and data in the smaller universe are
raised to the saturated universe by `ULift`; both keep the shape, and the block
epsilon relation is invariant under equivalences of the blocks.
-/

namespace Langlands

universe uF uV uW

namespace PadicField.TopologicalData.SquareIntegrableLanglandsDatum

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- A square-integrable datum with blocks in `max uF uV` presenting `π` gives a
datum with blocks in `uV`, of the same shape, presenting `π`. -/
theorem exists_small_isLanglandsQuotient {n : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (Langlands.GeneralLinear n F.Carrier)}
    (h : ∃ D : SquareIntegrableLanglandsDatum.{max uF uV, uF}
      F.canonicalTopologicalData n, D.IsLanglandsQuotient π) :
    ∃ d : SquareIntegrableLanglandsDatum.{uV, uF} F.canonicalTopologicalData n,
      d.IsLanglandsQuotient π := by
  let := F.canonicalTopologicalData.topology
  obtain ⟨D, hD⟩ := h
  choose b _ E using fun i =>
    padicIrreducibleSmoothSmallRealization.{uF, max uF uV, uV}
      p F F.canonicalTopologicalData (D.shape.size i) (D.blocks i) (D.irreducible i)
  exact ⟨D.withBlocks b (fun i => (E i).some),
    Classification.IsIrreducibleQuotient.of_equiv
      (D.withBlocksInducedEquiv b (fun i => (E i).some)) hD⟩

/-- If a square-integrable datum with blocks in `uV` presents `π`, so does its
`ULift` to blocks in `max uF uV`. -/
theorem universeLift_isLanglandsQuotient {n : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (Langlands.GeneralLinear n F.Carrier)}
    {d : SquareIntegrableLanglandsDatum.{uV, uF} F.canonicalTopologicalData n}
    (hd : d.IsLanglandsQuotient π) :
    (d.universeLift.{uF, uV, uF}).IsLanglandsQuotient π := by
  let := F.canonicalTopologicalData.topology
  exact Classification.IsIrreducibleQuotient.of_equiv d.universeLiftInducedEquiv hd

end PadicField.TopologicalData.SquareIntegrableLanglandsDatum

namespace RankinSelberg

open PadicField.TopologicalData

/-- The epsilon factor of a pair through Langlands data with saturated block
universes is also its epsilon factor through data with blocks in `uV` and `uW`. -/
theorem langlandsPairEpsilonUniverseComparison :
    LanglandsPairEpsilonUniverseComparisonStatement.{uF, uV, uW} := by
  intro p _ F ψ ν r t π σ e h
  let := F.canonicalTopologicalData.topology
  obtain ⟨hπ, hσ, hall⟩ := h
  refine ⟨SquareIntegrableLanglandsDatum.exists_small_isLanglandsQuotient.{uF, uV} hπ,
    SquareIntegrableLanglandsDatum.exists_small_isLanglandsQuotient.{uF, uW} hσ, ?_⟩
  intro d d' hd hd'
  obtain ⟨b, hb, rfl⟩ := hall (d.universeLift.{uF, uV, uF}) (d'.universeLift.{uF, uW, uF})
    (SquareIntegrableLanglandsDatum.universeLift_isLanglandsQuotient hd)
    (SquareIntegrableLanglandsDatum.universeLift_isLanglandsQuotient hd')
  refine ⟨b, fun i j => ?_, rfl⟩
  exact (IsPadicRankEpsilonFactor.congr_equiv
    (SmoothRep.universeLiftEquiv (d.blocks i))
    (SmoothRep.universeLiftEquiv (d'.blocks j))).mpr (hb i j)

end RankinSelberg

end Langlands
