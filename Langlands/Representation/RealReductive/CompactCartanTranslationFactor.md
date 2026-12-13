# Finite-dimensional translation factors

`IsCompactCartanTranslationFactor` groups the three conditions on the auxiliary module in `CompactCartanFundamentalSeriesStatement`. The module is finite dimensional and irreducible as a $(\mathfrak g,K)$-module, with a nonzero highest weight space for the given weight and the full positive system.

For a connected real reductive group with compact Cartan, `exists_compactCartanTranslationFactor` produces such a module for every dominant analytically integral weight. Its carrier has universe `max u v` for ambient algebra universe `u` and group universe `v`. The conclusion also records cyclic generation by a nonzero highest vector and irreducibility under the Lie algebra alone.

`CompactCartanFullFiniteHighestWeight` supplies a finite-dimensional cyclic Lie module. Pass to the simple quotient in the required universe by `CompactCartanFullIrreducibleHighestWeight`, retaining a nonzero highest generator. Since this generator has analytically integral weight, `CompactCartanIntegrate` supplies the compatible compact action. Every jointly stable subspace is Lie stable, proving irreducibility of the resulting pair. The effect of central character projection on tensor products is a separate question.
