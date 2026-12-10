# Multiplicities of compact types in the terms of a Harris expansion

Module `Langlands.Representation.RealReductive.Bridge.HarrisTermMultiplicity`.

The virtual relation of `K∞`-actions in `HarrisCommonBasicTraceExpansionStatement` is proved
through multiplicities of irreducible `K`-types (module
`Langlands.Representation.RealReductive.Bridge.HarrisCompactVirtualZeroMultiplicity`). This
module computes those multiplicities for the three kinds of terms: orthogonal sums of Harris
representations, basic representations at different parameters, and a Harris representation
expanded in the Grothendieck group. Here `m_τ(π)` is the dimension of the space of
`K`-intertwiners from `τ` into the Harish-Chandra space of `π`, for the maximal compact subgroup
`K` of `harrisSimilitude D C`. The content is internal to the Library.

## Results

- `finrank_gkIntertwiners_of_harrisOrthogonalEmbeddings D C Q hQ e he horth hspan d τ hτ`: for
  a finite orthogonal decomposition of a Hilbert representation `π` of `G` by intertwining
  isometric embeddings `e k` of Harris representations `Q k` with one central character,
  `m_τ(π) = ∑ k, m_τ(Q k)` for every continuous `τ`. Proof:
  `finrank_gkIntertwiners_orthogonalSum`, with admissibility of the `Q k` from
  `RealRepresentation.isAdmissibleLC_of_hasCentralCharacter`.
- `ParabolicPair.finrank_gkIntertwiners_normalizedInduction_eq D C hS52`: given
  `InductionBasicStatement`, for basic data `(P, δ, ν₁)` the multiplicities `m_τ(π_{δ,ν})` do
  not depend on `ν`. Proof: `InductionBasicStatement` makes every `π_{δ,ν}` admissible, and the
  identity of the compact picture (`ParabolicPair.normalizedInductionParameterEquiv`) commutes
  with `K`, so `finrank_gkIntertwiners_eq_of_compact` applies.
- `RealRepresentation.finrank_gkIntertwiners_eq_sum_of_expansion D C hS P hχ e he hadm a πj X Y
  hX hY hXY d τ hτ hirr`: given `KTypeMultiplicityStatement` in the universe `max w h` of the
  general expansion, let `π` be an admissible isometric model of a Harris representation `P`
  with a central character, and let `[X] = ∑ j, a j • [Y j]` in the Grothendieck group, where
  `X` is realized on `π` and `Y j` on `πj j`. Then `m_τ(P) = ∑ j, a j * m_τ(πj j)` for every
  irreducible continuous `τ`. Proof: `m_τ(P) = m_τ(π)` (`finrank_gkIntertwiners_eq_of_compact`),
  the multiplicities of realized modules are those of the Harish-Chandra spaces
  (`finrank_gkIntertwiners_of_isOfHilbertRepresentation`), and the Grothendieck identity gives
  the sum (`finrank_gkIntertwiners_eq_sum_of_grothendieck`).
