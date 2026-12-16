# Fine compact labels in the inducing principal series

`ParabolicPair.CharacterEvaluation` records a linear functional on a pair module
that transforms under the zero Levi by the inducing character and whose compact
translates separate vectors. This is the part of the compact picture needed to
bound the multiplicity of a fine label. For a minimal parabolic, the zero Levi
is compact. `exists_characterEvaluation` transports evaluation at the identity
on smooth representatives to any Harish-Chandra model of the normalized series
induced from the character. Covariance and separation follow from
`ParabolicEvaluation`.

Let $x$ be a nonzero vector in the inducing character space of a fine compact
label. The space has dimension one by `VoganFineMultiplicity`. If a covariant
functional vanishes at $x$, it vanishes at all translates of $x$ by the compact
normalizer. Indeed, the stabilizer of the character preserves the line, and
the other translates have distinct character from the inducing one. The common
kernel of all normalizer translates of the functional is therefore a nonzero
invariant subspace. Irreducibility under the normalizer gives vanishing on the
whole compact type. This proves `covariant_vanishes`.

Composing a compact intertwiner with evaluation gives such a covariant
functional. If its value at $x$ is zero then it vanishes everywhere, so the
intertwiner is zero by separation and equivariance. Thus a single scalar
determines the intertwiner. Existence from `VoganCompactOccurrence` gives
multiplicity exactly one (`occursOnceIn_inducing`). The direct sum lemma
`IsPairModuleDirectSum.unique_piece` then gives `unique_inducing_piece`.
Each fine label occurs in precisely one summand of the inducing decomposition
and occurs there with multiplicity one.
