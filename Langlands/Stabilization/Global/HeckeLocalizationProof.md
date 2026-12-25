# Passing from local characters to the two product arguments

`heckeLocalization` proves `HeckeLocalizationStatement`. Its three parts
use the following features of the product comparison in Arthur, *The
endoscopic classification of representations*, §3.5, pp. 158–164, and
Mok, *Endoscopic classification of representations of quasi-split unitary
groups*, arXiv:1206.0882v5, §4.3, pp. 98–100.

1. Apply `HeckeLocalRowsStatement` to each presentation. Its character
   formula gives the expansion, the finite classes give finite blocks,
   and the order is triangular. Apply `LocalCuspidalStatement` to the
   separating images for interpolation and bounded sections. The
   uniform product bound follows from `HeckeProductBoundsStatement`.
   Together with the orbital and spectral product identities these
   supply `Regular`.
2. A test in the compatible family space can be carried back by
   `E.families.symm`. Its character evaluations become precisely those
   of `E.positive`. Thus boundedness passes to this expansion. Apply
   `HeckeProductBlocksStatement` to the covering by regular products.
   For each block, carry every test of every probe back by the same
   equivalence. Both the outside zeros and the individual entries
   follow by equality of the summands. The index set, weights, terms
   and coefficients remain unchanged.
3. For a matched occurrence let $A$ be its integrated action composed
   on the left with its lift. Write $I$ for the equivalence and $a,b$
   for the scalars on the action and lift. Evaluation on vectors of
   the form $I\xi$ identifies the supplementary operator with
   $(ab)IAI^{-1}$. Rectangular trace cyclicity proves trace-class
   membership of the conjugate and identifies its trace with that of
   $A$. Homogeneity supplies the scalar $ab$. Triviality of the matched
   orbit would put the supplementary lift in its central subgroup,
   contrary to the chosen label. Together with the leading and entry
   equalities from the presentation, this supplies `AtLocalization`
   for the original product system.
