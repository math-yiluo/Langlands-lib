import Langlands.Representation.NormalizedIntertwining.SpehPairDominationInputs
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport
import Langlands.Representation.NormalizedIntertwining.SpehBlockImage
import Langlands.Representation.NormalizedIntertwining.SpehBlockQuotientData
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Classification.SquareIntegrableLanglandsClassificationProof
import Langlands.Representation.Classification.SpehUnitarizabilityProof

/-!
# Admissibility, Speh quotients and unitarizability of Speh blocks

A Speh block for `(δ, k)` (`IsSpehBlock`) is a representation isomorphic to the image of the
normalized longest operator on `δ[k/2] × δ[k/2 - 1] × ⋯ × δ[-k/2]`. This module shows that it
is admissible, that an irreducible Speh block is the Speh representation `u(δ, k + 1)` in the
sense of `Classification.SpehDatum.IsSpeh` (the quotient of MW 1989 §I.2 (1), p. 609, and
§I.5, p. 612), and hence unitarizable (Tadić 1986, Theorem A.8; MW 1989 §I.5 (1)). It also
reads irreducibility of both representations off a block-pair L-polynomial. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- The Speh datum `(δ, k + 1)` of rank `n` and length `k + 1`. -/
abbrev spehBlockDatum {n : ℕ} (hn : 0 < n)
    (δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) (k : ℕ) :
    Classification.SpehDatum.{uF, uV} F F.canonicalTopologicalData :=
  ⟨n, hn, k + 1, k.succ_pos, δ⟩

/-- A Speh block of an admissible representation is admissible: it embeds in the target of
the normalized operator, an induced representation of admissible blocks. -/
theorem IsSpehBlock.isAdmissible {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology; δ.IsAdmissible)
    (hV : IsSpehBlock F ψ ν hn δ k V) :
    letI := F.canonicalTopologicalData.topology
    V.IsAdmissible := by
  let T := F.canonicalTopologicalData
  let := T.topology
  obtain ⟨A, -, ⟨E⟩⟩ := hV
  obtain ⟨-, e, -, he, -⟩ := exists_imageFactorization A E
  exact isAdmissible_of_injective e he (induced_isAdmissible T (fun _ => hδ) _)

/-- An irreducible Speh block for `(δ, k)` of a discrete-series representation `δ` is the
Speh representation `u(δ, k + 1)`: it is an irreducible quotient of the centred induced
representation, and every irreducible quotient of that representation is isomorphic to it. -/
theorem IsSpehBlock.isSpeh {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hV : IsSpehBlock F ψ ν hn δ k V)
    (hirr : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible V.representation) :
    (spehBlockDatum hn δ k).IsSpeh V := by
  let T := F.canonicalTopologicalData
  let := T.topology
  let d := spehBlockDatum hn δ k
  have hd : d.IsDiscreteSeries := hδ
  obtain ⟨A, -, ⟨E⟩⟩ := hV
  obtain ⟨q, -, hq, -, -⟩ := exists_imageFactorization A E
  have hI : d.centeredInduced = induced T (BlockShape.uniform (k + 1) n hn) (fun _ => δ)
      (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) := by
    have h₀ : d.centeredInduced = induced T (BlockShape.uniform (k + 1) n hn) (fun _ => δ)
        (fun j => (d.exponent j : ℂ)) :=
      twistedProductInduced_eq_induced_real T (BlockShape.uniform (k + 1) n hn) _ d.exponent
    rw [h₀]
    congr 1
    funext j
    congr 1
    simp only [d, Classification.SpehDatum.exponent]
    push_cast
    ring
  have hquot : Classification.IsIrreducibleQuotient d.centeredInduced.representation
      V.representation := by
    rw [hI]
    exact ⟨hirr, q, hq⟩
  refine ⟨hd, hquot, fun π' hπ' => ?_⟩
  exact Classification.squareIntegrableLanglandsQuotientUniqueness.{uF, uV} F T d.degree
    (Nat.mul_pos k.succ_pos hn) (d.squareIntegrableLanglandsDatum hd) π' V hπ' hquot

/-- An irreducible Speh block of a discrete-series representation is unitarizable. -/
theorem IsSpehBlock.isUnitarizable {n : ℕ} {hn : 0 < n}
    {δ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)} {k : ℕ}
    {V : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((k + 1) * n) F.Carrier)}
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hV : IsSpehBlock F ψ ν hn δ k V)
    (hirr : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible V.representation) :
    letI := F.canonicalTopologicalData.topology
    IsUnitarizable V.representation :=
  Classification.spehUnitarizability.{uF, uV} F F.canonicalTopologicalData
    (spehBlockDatum hn δ k) hδ V (hV.isSpeh hδ hirr)

/-- Both representations of a pair with a block-pair L-polynomial are irreducible: the
relation requires each to be the Langlands quotient of a tempered Langlands datum. -/
theorem IsBlockPairLPolynomial.isIrreducible {n t : ℕ}
    {ρ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {ρ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {L : Polynomial ℂ} (hL : IsBlockPairLPolynomial F ψ ν ρ ρ' L) :
    letI := F.canonicalTopologicalData.topology
    Representation.IsIrreducible ρ.representation ∧
      Representation.IsIrreducible ρ'.representation := by
  cases n <;> cases t
  · exact False.elim hL
  · exact False.elim hL
  · exact False.elim hL
  · obtain ⟨⟨d, hd⟩, ⟨e, he⟩, -⟩ := hL
    exact ⟨hd.1, he.1⟩

end Langlands.NormalizedIntertwining
