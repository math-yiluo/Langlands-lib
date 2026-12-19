import Langlands.Endoscopy.TwistedGL.TemperedStandardHead
import Langlands.Representation.NormalizedIntertwining.QuotientImageCore
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalRefinement
import Langlands.Representation.Classification.TemperedBlockExhaustionProof
import Langlands.Representation.Classification.MaximalConeLifting

/-! # Irreducible heads of decreasing products of tempered GL blocks -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Classification NormalizedIntertwining

universe uF uV

section Helpers

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The real twist of a block by the exponent `0` is isomorphic to the block. -/
def segmentFactorZeroIso {r : ℕ}
    (A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) :
    letI := T.topology
    T.segmentFactor A 0 ≅ A := by
  letI := T.topology
  have h : twist (T.determinantPowerCharacter r 0) A.representation = A.representation := by
    rw [show T.determinantPowerCharacter r 0 = 1 from realPowerCharacter_zero _]
    exact twist_one _
  exact SmoothRep.mkIso (equivOfRepresentationEq h)

/-- A weakly decreasing product of irreducible tempered blocks of positive total rank
has an irreducible head. -/
theorem hasIrreducibleHead_twistedProductInduced {N : ℕ} (hN : 0 < N) (D : BlockShape N)
    (π : Blocks.{uF, max uF uV} T D) (v : Fin D.length → ℝ)
    (hπ : ∀ i, letI := T.topology
      Representation.IsIrreducible (π i).representation ∧ T.IsTempered (π i).representation)
    (hv : Antitone v) :
    letI := T.topology
    HasIrreducibleHead (T.twistedProductInduced D π v).representation := by
  let := T.topology
  have hex := fun i => temperedBlockExhaustion.{uF, uV} F T (D.size i) (D.positive i) (π i)
    (hπ i).1 (hπ i).2
  choose S σ hσ he using hex
  let e : ∀ i, π i ≅ T.twistedProductInduced (S i) (σ i) (fun _ => 0) := fun i =>
    (he i).some ≪≫ (T.normalizedProductInductionFunctor (S i)).mapIso
      (Pi.isoMk fun j => (segmentFactorZeroIso T (σ i j)).symm)
  let δ : Blocks.{uF, max uF uV} T (D.flatten S) := Parabolic.flattenedSmoothFamily F T D S σ
  have hδ : QuotientImage.IsUnitarySquareIntegrableBlocks.{uF, uV} T δ := fun k =>
    ⟨(hσ _ _).1, (hσ _ _).2.1.isAdmissible, (hσ _ _).2.2, (hσ _ _).2.1⟩
  let s : Fin (D.flatten S).length → ℂ := fun k =>
    let ij := (D.flattenBlockEquiv S).symm k
    (v ij.1 : ℂ) + ((0 : ℝ) : ℂ)
  have hs : Antitone fun k => (s k).re := by
    intro k k' hkk'
    have h := hv (D.flattenOuter_mono S hkk')
    simpa [s, BlockShape.flattenOuter] using h
  obtain ⟨-, -, -, hhead⟩ := QuotientImage.exists_upper_opposite T hN δ hδ s hs
  let E := (yEquiv T D π v).trans
    (refinementSourceEquiv T D S π σ (fun _ _ => 0) (fun j => (v j : ℂ)) e)
  obtain ⟨W, _, _, ρ, hρ⟩ := hhead
  exact ⟨W, _, _, ρ, hρ.of_equiv E.symm⟩

/-- The real twisted product in the reversed order, with the order-reversing permutation
written through `permutedShape`, is the product over the reversed shape of the twisted
blocks read backwards. -/
theorem nonempty_reversed_iso {N : ℕ} (D : BlockShape N) (π : Blocks.{uF, max uF uV} T D)
    (v : Fin D.length → ℝ) :
    letI := T.topology
    Nonempty (T.twistedProductInduced (permutedShape D Fin.revPerm)
        (permutedBlocks Fin.revPerm π) (fun i => v (Fin.revPerm⁻¹ i)) ≅
      (T.normalizedProductInductionFunctor.{uF, max uF uV} D.reverse).obj
        (fun j => T.twistedBlocks D π v j.rev)) := by
  let := T.topology
  refine QuotientImage.nonempty_productInduced_iso T _ _ _ _ (OrderIso.refl _) fun i => ?_
  exact RankIso.refl _

/-- For strictly decreasing exponents, the image of every nonzero intertwiner from the
product to the reversed product is an irreducible head. -/
theorem isIrreducibleHead_range_of_strictAnti {N : ℕ} (hN : 0 < N) (D : BlockShape N)
    (π : Blocks.{uF, max uF uV} T D) (v : Fin D.length → ℝ)
    (hπ : ∀ i, letI := T.topology
      Representation.IsIrreducible (π i).representation ∧ T.IsTempered (π i).representation)
    (hv : StrictAnti v)
    (A : letI := T.topology
      (T.twistedProductInduced D π v).representation.IntertwiningMap
        (T.twistedProductInduced (permutedShape D Fin.revPerm)
          (permutedBlocks Fin.revPerm π) (fun i => v (Fin.revPerm⁻¹ i))).representation)
    (hA : A ≠ 0) :
    letI := T.topology
    IsIrreducibleHead (T.twistedProductInduced D π v).representation
      A.range.toRepresentation := by
  let := T.topology
  let t : T.TemperedLanglandsDatum.{max uF uV, uF} N :=
    { shape := D
      blocks := π
      irreducible := fun i => (hπ i).1
      tempered := fun i => (hπ i).2
      exponent := v
      strictAnti := hv }
  have hhead := hasIrreducibleHead_twistedProductInduced T hN D π v hπ hv.antitone
  obtain ⟨eX⟩ := QuotientImage.nonempty_standardModule_iso_upper T t
  obtain ⟨eR⟩ := nonempty_reversed_iso T D π v
  obtain ⟨eY⟩ := QuotientImage.nonempty_reversedProduct_iso_opposite T t
  exact isIrreducibleHead_range_of_iso eX (eR ≪≫ eY)
    (fun f hf => TemperedOppositeImage.isIrreducible_image T hN t f hf) hhead A hA

end Helpers

/-- The irreducible head assertions for the two exponent orders of the standard module. -/
theorem temperedStandardHead : TemperedStandardHeadStatement.{uF, uV} := by
  intro p _ F T N hN D π v hπ hv X Y
  refine ⟨hasIrreducibleHead_twistedProductInduced T hN D π v hπ hv, fun hstrict A hA => ?_⟩
  have h := isIrreducibleHead_range_of_strictAnti T hN D π v hπ hstrict
  exact h A hA

end Langlands.Endoscopy.TwistedGL
