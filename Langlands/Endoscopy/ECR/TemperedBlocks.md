# Tempered block multiplicities and segment interiors

In Appendix C.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, p. 170, the parameter $\phi'$ replaces each occurrence of $\rho\boxtimes S_{2x+1}$ by $\rho\boxtimes S_{2x-1}$. This module gives the multisegment interpretation of that change on the GL side. A `TemperedBlock` records a unitary cuspidal datum $\rho$ and a positive integer $l$. Its `segment` is the length-$l$ segment with initial exponent $-(l-1)/2$. The cuspidal data here are already on the representation side of the local correspondence.

The centered-segment equality criterion of `TadicBlockCombinatorics` makes the label map injective. Consequently `count` identifies the multiplicity of a block with that of its segment, including multiplicity zero. `common` uses the unitary center calculation of `SpehPair` to show that all the resulting segments have center zero.

For $l>1$, `shorter` gives one block of length $l-2$ if $l>2$ and the empty multiset if $l=2$. In `map_shorter`, deleting the two endpoints leaves precisely this label. For $l>2$ the shifted base has exponent $1-(l-1)/2=-((l-2)-1)/2$. The operation `shorten` keeps all other blocks and adds the original multiplicity of this replacement. Filtering commutes with the injective segment map, so `map_shorten` gives exactly `trimCopies`, even if the shorter label was already present.

`trimming` combines these facts to obtain `CenteredTrimming` for two actual irreducible admissible representations given their Langlands head identifications with the original and shortened multisegments. This implication leaves the local correspondence, the two head identifications and the realization of the endpoint tests as separate inputs.
