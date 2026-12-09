# Step 2 of MW §I.8 (ii) for square-integrable blocks from four results of MW §I

Module `Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRangeReduction`.
The file states an implication and contains no proof.

`SquareIntegrableSegmentRangeReductionStatement` (universes `uF`, `uV`) is the implication

`NormalizedCocycleStatement → TemperedHolomorphyStatement → UnlinkedSpehPairStatement →
LanglandsQuotientImageStatement → SquareIntegrableSegmentRangeStatement`.

`SquareIntegrableSegmentRangeStatement` (module `SquareIntegrableSegmentRange`) is the range
equality of step 2 of the proof of Lemma I.8 (ii) for square-integrable blocks: in the data of
`SquareIntegrableSegmentDiagramStatement`, at every point satisfying (a) and (c), the values of
`N(w, ρ, λ(t))` and `N(ww', π', λ'(t))` have the same range. The other statements are those of the
modules `Cocycle`, `TemperedHolomorphy`, `SpehPairHolomorphy` and `LanglandsQuotientImage`. They
formalize, for a p-adic field, results of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`; PDF page = printed
page − 603):

- §I.1 (1): the cocycle relation of the normalized intertwining operators;
- §I.1 (2): holomorphy and nonvanishing of the normalized operators for tempered blocks;
- §I.6.3, Lemma (ii), printed p. 622: holomorphy and irreducibility for two unlinked Speh blocks;
- §I.2 (1): the Langlands quotient as the image of the longest normalized operator;
- §I.8, Lemma (ii), printed pp. 634–638: the surjectivity onto the image of the reversal, which MW
  prove at `s = 0` under their condition (*) from these results.
