# Simple-character class cover

The theorem `simpleCharacterClassCover` proves
`SimpleCharacterClassCoverStatement.{uF, uV}`, the fixed-depth upper bound in
Bushnell and Kutzko, *Simple types in GL(N): computing conjugacy classes*
(1994), (2.3), printed p. 119 (PDF p. 132).
[Statement](SimpleCharacterClassCoverStatement.md)

Fix a nonarchimedean local field, a finite-dimensional vector space over it,
an additive character trivial on the maximal ideal and nontrivial on the
valuation ring, and an indexed lattice chain defining a hereditary order
`𝔄` with radical `𝔓`. For `0 ≤ m < n`, the theorem gives a function `Φ` on the
simple strata `[𝔄,n,m,β]` on the chain. Each `Φ[𝔄,n,m,β]` belongs to the
stratum's set of subgroup-character pairs `Ĉ(𝔄,m,β)`. If
`β' − u⁻¹ β u ∈ 𝔓^{−m}` for some `u ∈ U(𝔄)`, the two assigned pairs are
`U(𝔄)`-conjugate. Every pair in the union of the depth-`m` character sets at
level `n` is `U(𝔄)`-conjugate to an assigned pair.

## Proof

`intertwinedUnitCharacter` factors a character on a positive unit
filtration subgroup through the determinant image when every ambient unit
intertwines it. Applying it at index `m + 1` in
`simpleCharacterCentralizerDeterminant_of_unitFiltration` gives the
determinant criterion over the centralizer field. For two characters of the
same stratum, the covariance formula has the same multiplier on the two
conjugation comparisons. Its cancellation gives the ratio intertwining
in `simpleCharacterRatioIntertwining_of_covariance`.
`simpleCharacterCoherenceFromRatios` combines these facts with the lattice
and group formulas, restriction, and simple-character intertwining to
derive coherence by restricting to a common depth for two core
approximations. [Common core comparison](SimpleCharacterCommonCore.md)

`simpleCharacterLoweringReduction` uses coherence along with the group
formulas, restriction, choice, intertwining, pairing, covariance, and
approximation to give lowering. Approximation, restriction, and
intertwining give residue comparison via
`simpleCharacterResidueComparisonReduction`. Lowering, residue comparison,
and `nonsplitFundamentalSimple` give critical translation via
`simpleCharacterCriticalTranslationReduction`. The theorem
`simpleCharacterTranslationReduction` gives the Translation Principle from
critical translation, lowering, restriction, choice, and approximation.
[Translation reduction](SimpleCharacterTranslationReduction.md)

`simpleCharacterClassCoverReduction` applies approximation, conjugation,
choice, restriction, coherence, translation, and covariance to prove the
cover. Its downward induction builds an injection from character classes
to stratum classes by comparing the fibres of restriction, then uses
conjugation to obtain a representative pair in each stratum's own
character set. [Class cover reduction](SimpleCharacterClassCoverReduction.md)

## Source

Literature ID `bushnell-kutzko-1994-simple-types-conjugacy-classes`,
SHA-256 `fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`.
