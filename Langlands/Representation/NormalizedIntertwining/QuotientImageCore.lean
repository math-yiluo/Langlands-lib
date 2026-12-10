import Langlands.Representation.NormalizedIntertwining.QuotientImageOpposite
import Langlands.Representation.Classification.ImageHeadTransport
import Langlands.Representation.Classification.RegularLanglandsHeadExistenceProof

/-!
# The image of a nonzero map `I(δ, s) → I(wδ, ws)` is the irreducible head

For irreducible, admissible, unitarizable, square-integrable blocks `δ_i` of positive
total rank, `Re(s_1) ≥ ⋯ ≥ Re(s_r)` and `w` the order-reversing permutation, the image of
every nonzero intertwiner `I(δ, s) → I(wδ, ws)` is the irreducible head of `I(δ, s)`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.QuotientImage

open CategoryTheory GeneralLinear Classification RelativeOppositeImage TemperedOppositeImage

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The standard module of Langlands data in tempered form is the normalized upper
induction of the tensor product of its twisted blocks. -/
theorem nonempty_standardModule_iso_upper {N : ℕ}
    (t : T.TemperedLanglandsDatum.{max uF uV, uF} N) :
    letI := T.topology
    Nonempty (t.standardModule ≅ upper T t.shape (twistedTensor T t)) := by
  let := T.topology
  exact ⟨SmoothRep.mkIso (Representation.Equiv.refl _)⟩

/-- `I(δ, s)` has an irreducible head when it is isomorphic to the standard module of
Langlands data in tempered form. -/
theorem hasIrreducibleHead_induced {N : ℕ} (hN : 0 < N) {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re)
    (t : T.TemperedLanglandsDatum.{max uF uV, uF} N)
    (eind : (squareIntegrableDatum T δ hδ s hs).induced ≅ t.standardModule) :
    letI := T.topology
    HasIrreducibleHead (induced T B δ s).representation := by
  let := T.topology
  obtain ⟨π, hπ⟩ := glRegularLanglandsHeadExistence.{uF, uV} p F T N hN t
  exact ⟨_, _, _, π.representation,
    IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso eind.symm) hπ⟩

/-- `I(δ, s)` is the standard module of a grouping of its twisted blocks into Langlands
data in tempered form, `I(wδ, ws)` is the opposite induction of the same Levi
representation, and `I(δ, s)` has an irreducible head. -/
theorem exists_upper_opposite {N : ℕ} (hN : 0 < N) {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re) :
    letI := T.topology
    ∃ t : T.TemperedLanglandsDatum.{max uF uV, uF} N,
      Nonempty (induced T B δ s ≅ upper T t.shape (twistedTensor T t)) ∧
      Nonempty (induced T (permutedShape B Fin.revPerm) (permutedBlocks Fin.revPerm δ)
        (permutedParameter Fin.revPerm s) ≅ opposite T t.shape (twistedTensor T t)) ∧
      HasIrreducibleHead (induced T B δ s).representation := by
  let := T.topology
  obtain ⟨hSI, t, q, -, hqs, hqexp, hqblk, ⟨eind⟩⟩ :=
    squareIntegrableEqualExponentGrouping.{uF, uV} F T N hN (squareIntegrableDatum T δ hδ s hs)
  choose C ec hc _ hC using hqblk
  obtain ⟨eup⟩ := nonempty_standardModule_iso_upper T t
  have eX : induced T B δ s ≅ upper T t.shape (twistedTensor T t) := eind ≪≫ eup
  have hY := nonempty_reversed_iso_opposite T δ hδ s hs t q hqs hqexp C ec _ hC
    (fun j k => rankIso_of_heq T (hc j k) (Lean.Grind.eqRec_heq _ _)) hSI
  exact ⟨t, ⟨eX⟩, hY, hasIrreducibleHead_induced T hN δ hδ s hs t eind⟩

/-- For positive total rank, the image of every nonzero intertwiner
`I(δ, s) → I(wδ, ws)` is the irreducible head of `I(δ, s)`. -/
theorem isIrreducibleHead_range {N : ℕ} (hN : 0 < N) {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re)
    (A : InducedMap T B δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s))
    (hA : A ≠ 0) :
    letI := T.topology
    IsIrreducibleHead (induced T B δ s).representation A.range.toRepresentation := by
  let := T.topology
  obtain ⟨t, ⟨eX⟩, ⟨eY⟩, hhead⟩ := exists_upper_opposite T hN δ hδ s hs
  exact isIrreducibleHead_range_of_iso eX eY
    (fun f hf => TemperedOppositeImage.isIrreducible_image T hN t f hf) hhead A hA

end Langlands.NormalizedIntertwining.QuotientImage
