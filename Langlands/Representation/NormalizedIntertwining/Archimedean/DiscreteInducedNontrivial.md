# Nontriviality of induction from archimedean discrete series

`DiscreteInducedNontrivialFor F S` states that for a block shape `B` of `N` and a family
`δ` of irreducible admissible blocks, if each block belongs to the discrete series in the
parameter system `S`, then `inducedKFinite δ s` contains a nonzero vector for every complex
parameter `s`. The field `F` carries the `RCLike` and `MeasurableSpace` structures used by
the parameter system. The module proves the proposition for the real and complex parameter
systems.

The real and complex singleton lemmas require irreducible admissible blocks and a specified
singleton Langlands parameter for each block. In the real case the rank of each parameter
equals the block size by `RealCartanBlockLayout.realRank_singleton`. The rank identity
`LeviTensor.realRank_twistedList` gives the total rank after twisting, so
`realStandardNontrivial` applies. In the complex case a singleton parameter forces its
block size to be one. The length identity `LeviTensor.length_complexTwistedList` gives the
length after twisting, so `complexStandardNontrivial` applies.

The equivalences `LeviTensor.exists_realInducedEquiv` in `LeviRealStandard` and
`LeviTensor.exists_complexInducedEquiv` in `LeviComplexStandard` transport nontriviality
from the twisted standard modules to the induced spaces. By the definition of
`IsDiscreteSeriesBlock` in `NormalizingFactor`, each discrete-series hypothesis supplies
a singleton parameter, which gives the discrete-series corollaries.
