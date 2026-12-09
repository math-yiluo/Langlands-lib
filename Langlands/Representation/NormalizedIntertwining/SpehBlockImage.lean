import Langlands.Representation.Classification.TadicUnitaryStatement
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage
import Langlands.Representation.Smooth.Transfer.SubquotientProof

/-!
# Centered Speh blocks as intertwining images

The longest-operator image theorem gives the Speh image hypothesis of MW
§I.8 at the centered exponents.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- The complex-parameter model agrees with real twisting at real parameters. -/
theorem twistedProductInduced_eq_induced_real (T : F.TopologicalData)
    {N : ℕ} (B : BlockShape N) (δ : Blocks.{uF, uV} T B) (s : Fin B.length → ℝ) :
    T.twistedProductInduced B δ s = induced T B δ (fun j => (s j : ℂ)) := by
  let := T.topology
  change (T.normalizedProductInductionFunctor B).obj _ =
    (T.normalizedProductInductionFunctor B).obj _
  apply congrArg (T.normalizedProductInductionFunctor B).obj
  funext j
  simp only [twistedBlocks, PadicField.TopologicalData.twistedBlocks,
    PadicField.TopologicalData.segmentFactor]
  congr 1
  exact (T.determinantComplexPower_ofReal (B.size j) (s j)).symm

set_option maxHeartbeats 1000000 in
/-- At the centered exponents, the longest-operator image is isomorphic to
the Speh quotient. This gives a value and the isomorphism used for each
square-integrable segment of the diagram. -/
theorem exists_normalizedValue_range_equiv_speh
    (hL : LanglandsQuotientImageStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (d : Classification.SpehDatum.{uF, uV} F F.canonicalTopologicalData)
    (S : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier))
    (hS : d.IsSpeh S) :
    ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform d.length d.rank d.rank_pos)
        Fin.revPerm (fun _ => d.delta) (fun j => (d.exponent j : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv S.representation) := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let B := BlockShape.uniform d.length d.rank d.rank_pos
  let s : Fin B.length → ℂ := fun j => (d.exponent j : ℂ)
  have hs : Antitone (fun j => (s j).re) := by
    intro i j hij
    change i.val ≤ j.val at hij
    have h : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
    simp only [s, Complex.ofReal_re, Classification.SpehDatum.exponent]
    linarith
  obtain ⟨hirr, hunit, hsq⟩ := hS.1
  obtain ⟨⟨P, hP, hreg⟩, hhead⟩ :=
    hL p F ψ ν d.degree B (fun _ => d.delta)
      (fun _ => ⟨hirr, hsq.isAdmissible, hunit, hsq⟩) s hs
  let A := P.value s
  have hA : IsNormalizedValue F ψ ν (B := B) Fin.revPerm (fun _ => d.delta) s A :=
    ⟨P, hP, hreg, rfl⟩
  obtain ⟨hirrR, q, hq, _⟩ := hhead A hA
  let I := induced T B (fun _ => d.delta) s
  let R : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear d.degree F.Carrier) :=
    SmoothRep.of _ (isSmooth_of_surjective q hq I.isSmooth)
  have hquot : Classification.IsIrreducibleQuotient I.representation R.representation :=
    ⟨hirrR, q, hq⟩
  have hI : d.centeredInduced = I := twistedProductInduced_eq_induced_real T B _ d.exponent
  have hquotS : Classification.IsIrreducibleQuotient d.centeredInduced.representation
      R.representation := by
    rw [hI]
    exact hquot
  obtain ⟨e⟩ := hS.2.2 R hquotS
  exact ⟨A, hA, ⟨SmoothRep.equivOfIso e⟩⟩

end Langlands.NormalizedIntertwining
