# Duality for opposite classical blocks

`PadicBlockDualityStatement` supplies the duality needed when pairing opposite weights in the p-adic application of AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean case is separate. The statement uses the mixed and signed-square models in `ClassicalReflection` and the Artin convention of `Parameter.artinFactorPair`.

For two matrix parameters $X,Y$ over the Weil group of a finite extension, the dual of the Artin pair for $X\otimes Y^\vee$ is isomorphic to the Artin pair for $Y\otimes X^\vee$. For $\delta^2=1$, the dual of the Artin pair for the signed square of $X$ is isomorphic to that for the signed square of any parameter $Z$ in the class of $X^\vee$. These are isomorphisms of Weil–Deligne representations, with monodromy included.

Over the base field, suppose `BlockPairs L X pair` and write a nonzero restricted coroot as $\chi-\chi'$ using restricted standard weights. In the case $\chi'=-\chi$, require the parameter on the second block to have the same dimension and the contragredient class of the first. Then the pair at $-(\chi-\chi')$ is isomorphic to the dual of the pair at $\chi-\chi'$. The statement applies to the classical mixed and signed-square blocks. It does not address the induced or Asai models for unitary groups.
