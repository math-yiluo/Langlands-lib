import Langlands.Representation.NormalizedIntertwining.GenericSegmentImage
import Langlands.Representation.NormalizedIntertwining.LanglandsQuotientImage
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Representation.Induction.NormalizedProductCharacterTwist

/-!
# Centered and translated segment heads

Real induction parameters recover determinant-power twists. A common shift of the
parameters twists the induced representation and its irreducible head by one
determinant character. The Langlands quotient image assertion supplies the head
of the centered descending segment as a smooth image.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

theorem induced_ofReal (T : F.TopologicalData) {N : ℕ} (B : BlockShape N)
    (δ : Blocks.{uF, uV} T B) (u : Fin B.length → ℝ) :
    induced T B δ (fun i => (u i : ℂ)) = T.twistedProductInduced B δ u := by
  let := T.topology
  change (T.normalizedProductInductionFunctor B).obj
      (twistedBlocks T B δ (fun i => (u i : ℂ))) =
    (T.normalizedProductInductionFunctor B).obj (T.twistedBlocks B δ u)
  congr 1
  funext i
  change (δ i).twist (T.determinantComplexPower (B.size i) (u i : ℂ))
      (T.isOpen_ker_determinantComplexPower (B.size i) (u i : ℂ)) =
    (δ i).twist (T.determinantPowerCharacter (B.size i) (u i))
      (T.isOpen_ker_determinantPowerCharacter (B.size i) (u i))
  congr 1
  exact T.determinantComplexPower_ofReal (B.size i) (u i)

/-- Translating every block exponent by `x` twists the product by `|det|^x`. -/
def twistedProductTranslationEquiv (T : F.TopologicalData) {N : ℕ} (B : BlockShape N)
    (δ : Blocks.{uF, uV} T B) (u : Fin B.length → ℝ) (x : ℝ) :
    letI := T.topology
    (twist (T.determinantPowerCharacter N x) (T.twistedProductInduced B δ u).representation).Equiv
      (T.twistedProductInduced B δ (fun i => x + u i)).representation := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  let χ : Induction.SmoothCharacter ℂ F.Carrierˣ :=
    ⟨realPowerCharacter T.normalizedAbsUnits x,
      isOpen_ker_realPowerCharacter _ T.isOpen_ker_normalizedAbsUnits x⟩
  have e :
      (twist (T.determinantPowerCharacter N x)
        (T.twistedProductInduced B δ u).representation).Equiv
        (T.normalizedProductInduced B (fun i => twist (T.determinantPowerCharacter (B.size i) x)
          (T.segmentFactor (δ i) (u i)).representation)) :=
    T.normalizedProductDeterminantTwistEquiv B χ
      (fun i => (T.segmentFactor (δ i) (u i)).representation)
  have eblocks (i : Fin B.length) :
      (twist (T.determinantPowerCharacter (B.size i) x)
        (T.segmentFactor (δ i) (u i)).representation).Equiv
        (T.segmentFactor (δ i) (x + u i)).representation :=
    equivOfRepresentationEq (by
      change twist (T.determinantPowerCharacter (B.size i) x)
          (twist (T.determinantPowerCharacter (B.size i) (u i)) (δ i).representation) =
        twist (T.determinantPowerCharacter (B.size i) (x + u i)) (δ i).representation
      unfold PadicField.TopologicalData.determinantPowerCharacter
      rw [twist_twist, realPowerCharacter_add])
  exact e.trans (T.normalizedProductInducedEquiv B eblocks)

/-- The determinant twist of the head is the head at the translated exponents. -/
theorem isIrreducibleHead_translate (T : F.TopologicalData) {N : ℕ} (B : BlockShape N)
    (δ : Blocks.{uF, uV} T B) (u : Fin B.length → ℝ) (x : ℝ) :
    letI := T.topology
    ∀ J : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier),
      Classification.IsIrreducibleHead (T.twistedProductInduced B δ u).representation
        J.representation →
      Classification.IsIrreducibleHead
        (T.twistedProductInduced B δ (fun i => x + u i)).representation
        (T.segmentFactor J x).representation := by
  let := T.topology
  intro J hJ
  exact ((Classification.isIrreducibleHead_twist_iff (T.determinantPowerCharacter N x)
    _ _).mpr hJ).of_equiv (twistedProductTranslationEquiv T B δ u x)

set_option maxHeartbeats 500000 in
/-- The Langlands quotient image for one string of repeated square-integrable blocks. -/
theorem exists_centeredSegmentHead (hL : LanglandsQuotientImageStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {r : ℕ} (hr : 0 < r) (k : ℕ)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier))
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation) :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let B := BlockShape.uniform (k + 1) r hr
    let u : Fin B.length → ℝ := fun j => (k : ℝ) / 2 - (j : ℕ)
    let s : Fin B.length → ℂ := fun j => (u j : ℂ)
    let δs : Blocks.{uF, max uF uV} T B := fun _ => δ
    ∃ J : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * r) F.Carrier),
      (∃ A : InducedMap T B δs s (permutedBlocks Fin.revPerm δs)
          (permutedParameter Fin.revPerm s),
        IsNormalizedValue F ψ ν Fin.revPerm δs s A ∧
        Nonempty (A.range.toRepresentation.Equiv J.representation)) ∧
      Classification.IsIrreducibleHead
        (T.twistedProductInduced B δs u).representation J.representation := by
  intro T B u s δs
  let := T.topology
  have hadm : δ.IsAdmissible :=
    Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible F T
      δ.representation δ.isSmooth hδ.1
  have hu : Antitone (fun j => (s j).re) := by
    intro i j hij
    simp only [s, Complex.ofReal_re, u]
    exact sub_le_sub_left (Nat.cast_le.mpr (show (i : ℕ) ≤ (j : ℕ) from hij)) _
  obtain ⟨hhol, hhead⟩ := hL p F ψ ν ((k + 1) * r) B δs
    (fun _ => ⟨hδ.1, hadm, hδ.2⟩) s hu
  obtain ⟨P, hP, hreg⟩ := hhol
  let A := P.value s
  have hA : IsNormalizedValue F ψ ν Fin.revPerm δs s A := ⟨P, hP, hreg, rfl⟩
  let I' := induced T (permutedShape B Fin.revPerm) (permutedBlocks Fin.revPerm δs)
    (permutedParameter Fin.revPerm s)
  have hs : IsSmooth A.range.toRepresentation := by
    intro v
    obtain ⟨K, hK⟩ := I'.isSmooth (v : I')
    exact ⟨K, fun g => Subtype.ext (hK g)⟩
  let J := SmoothRep.of A.range.toRepresentation hs
  have hJ : Nonempty (A.range.toRepresentation.Equiv J.representation) :=
    ⟨Representation.Equiv.refl _⟩
  have heq : induced T B δs s = T.twistedProductInduced B δs u := induced_ofReal T B δs u
  have h := (congrArg (fun I => Classification.IsIrreducibleHead I.representation
    J.representation) heq).mp (hhead A hA)
  exact ⟨J, ⟨A, hA, hJ⟩, h⟩

end Langlands.NormalizedIntertwining
