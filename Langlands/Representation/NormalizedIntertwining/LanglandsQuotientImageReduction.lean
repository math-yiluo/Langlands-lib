import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage
import Langlands.Representation.NormalizedIntertwining.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.TemperedStrictHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.NonzeroLongestIntertwinerImageProof
import Langlands.Representation.Classification.LeviDiscreteSeriesTemperedProof

/-!
# The Langlands quotient image from tempered holomorphy

Mœglin–Waldspurger (1989), §I.2 (1) follows from §I.1 (2): holomorphy and
nonvanishing of `N(w, δ, ·)` at `s` for the longest element `w`, together with the
fact that the image of every nonzero intertwiner `I(δ, s) → I(wδ, ws)` is the
irreducible head of `I(δ, s)`. For strictly decreasing real parts,
`temperedStrictHolomorphy` supplies the analytic input.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis QuotientImage

universe uF uV

private theorem irreducibleAdmissibleTemperedBlocks {p : ℕ} [Fact p.Prime]
    {F : PadicField.{uF} p} (T : F.TopologicalData) {N : ℕ} {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ) :
    ∀ i, letI := T.topology
      Representation.IsIrreducible (δ i).representation ∧ (δ i).IsAdmissible ∧
        T.IsTempered (δ i).representation := by
  let := T.topology
  intro i
  refine ⟨(hδ i).1, (hδ i).2.1, ?_⟩
  intro μ _
  let := T.centralQuotientMeasurableSpace (B.size i)
  have := T.centralQuotientBorelSpace (B.size i)
  have := T.generalLinearTopologicalGroup (B.size i)
  exact isTemperedModCenter_of_squareIntegrable μ ((hδ i).2.2.2 μ)

/-- `LanglandsQuotientImageStatement` follows from `TemperedHolomorphyStatement`. -/
theorem langlandsQuotientImage_of_temperedHolomorphy
    (hT : TemperedHolomorphyStatement.{uF, uV}) :
    LanglandsQuotientImageStatement.{uF, uV} := by
  intro p _ F ψ ν N B δ hδ s hs
  let T := F.canonicalTopologicalData
  have hinv : ∀ ij ∈ permutationInversions B.length Fin.revPerm, 0 ≤ (s ij.1 - s ij.2).re := by
    intro ij hij
    have hlt : ij.1 < ij.2 := (Finset.mem_filter.mp hij).2.1
    rw [Complex.sub_re, sub_nonneg]
    exact hs hlt.le
  obtain ⟨hhol, hne⟩ := hT p F ψ ν N B δ
    (irreducibleAdmissibleTemperedBlocks.{uF, uV} T δ hδ) Fin.revPerm s hinv
  exact ⟨hhol, fun A hA =>
    nonzeroLongestIntertwinerImage.{uF, uV} p F T N B δ hδ s hs A (hne A hA)⟩

/-- In the strict chamber, the longest normalized operator is holomorphic
and each value realizes the irreducible head. -/
theorem strictLanglandsQuotientImage (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (δ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} F.canonicalTopologicalData δ)
    (s : Fin B.length → ℂ) (hs : StrictAnti fun i => (s i).re) :
    IsNormalizedHolomorphicAt F ψ ν Fin.revPerm δ s ∧
      ∀ A, IsNormalizedValue F ψ ν Fin.revPerm δ s A →
        letI := F.canonicalTopologicalData.topology
        Classification.IsIrreducibleHead
          (induced F.canonicalTopologicalData B δ s).representation A.range.toRepresentation := by
  let T := F.canonicalTopologicalData
  have hinv : ∀ ij ∈ permutationInversions B.length Fin.revPerm, 0 < (s ij.1 - s ij.2).re := by
    intro ij hij
    rw [Complex.sub_re, sub_pos]
    exact hs (Finset.mem_filter.mp hij).2.1
  obtain ⟨hhol, hne⟩ := temperedStrictHolomorphy.{uF, uV} p F ψ ν N B δ
    (irreducibleAdmissibleTemperedBlocks.{uF, uV} T δ hδ) Fin.revPerm s hinv
  exact ⟨hhol, fun A hA =>
    nonzeroLongestIntertwinerImage.{uF, uV} p F T N B δ hδ s hs.antitone A (hne A hA)⟩

end Langlands.NormalizedIntertwining
