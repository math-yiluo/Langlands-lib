# The actual singleton segment socle

The module works over a nonarchimedean local field package `F` with topological
data `T`, in the namespace
`Langlands.AllFieldBZ.Classification.SegmentSingleton`.

## Definitions

- `singleton T ρ` is the segment \([\rho,\rho]\) with base the cuspidal datum
  \(\rho\) and length one.
- `singleton_degree` says that the degree of `singleton T ρ` is
  \(\operatorname{rank}\rho\).
- `castRank T h A` transports a smooth representation \(A\) of
  \(\mathrm{GL}_r(F)\) along an equality \(h : r = s\) to a smooth
  representation of \(\mathrm{GL}_s(F)\), by rewriting with \(h\).

## The singleton induction is its block

`singleton_isSegmentSocle` takes a supercuspidal representation \(A\) that
represents \(\rho\). It proves that \(A\), transported by `castRank` along
`singleton_degree`, is an actual socle (`IsSegmentSocle`) of `singleton T ρ`.

The private `singletonInducedEquiv` gives the key equivalence. By definition,
the segment induction `segmentInduced (singleton T ρ) A` is the one-block
normalized product `cuspidalProductInduced` of the segment factor at index
\(0\). That factor is \(A\) twisted by the zero real power of the determinant
character, and `realPowerCharacter_zero` with `twist_one` removes the twist.
`singleBlockNormalizedProductEquiv` identifies a one-block normalized induction
with its block, reindexed along `finCongr`. The private `castRankEquiv`
matches that reindexed block with `castRank`. So the induced representation is
equivalent to the transported block. The block is irreducible because \(A\) is
irreducible, and the cast preserves irreducibility. The inverse equivalence
embeds the transported block into the induced representation, and the same
equivalence makes the induced representation irreducible. Every irreducible
embedding into an irreducible representation has full image, so the
transported block is the irreducible socle of the induced representation
(`IsIrreducibleSubrepresentation.isIrreducibleSocle_of_irreducible`).

## Singleton socles are supercuspidal

`isSupercuspidal_of_isSegmentSocle_length_one` gives the converse: every actual
socle \(\pi\) of a segment of length one is supercuspidal. The proof lifts the
transported block to the universe of \(\pi\) (`SmoothRep.universeLift`). The
socle \(\pi\) embeds in the segment induction, which is equivalent to the lifted
block, and that block is irreducible. The socle relation therefore makes
\(\pi\) equivalent to the lifted block
(`IsIrreducibleSocle.nonempty_equiv_of_subrepresentation`). Supercuspidality
transfers along this equivalence by `GeneralLinear.isSupercuspidal_of_equiv`.

## Source

These results are the singleton case of Zelevinsky (1980), §3.1, printed
pp. 180–181. There \(\langle\Delta\rangle\) is the unique irreducible
submodule of \(\rho\times\nu\rho\times\cdots\times\rho'\), and "any
\(\rho\in\mathcal C\) is expressed as \(\langle[\rho,\rho]\rangle\)".

[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
