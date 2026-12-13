# Twisting the first block of the Levi local coefficient

`firstBlockPower` pulls the determinant power of exponent $u$ back along the first projection of the two-block Levi. On the induced representation, the first block twist at $s$ is the product of the original section at $s+u$ with the ambient determinant power of exponent $u/2$. Indeed, adding $u/2$ to each of the shifted exponents gives $s/2+u$ and $-s/2$. `shahidiSourceFunctions_twistFirst` identifies the full sets of sections via the normalized induction equivalence.

The ambient character is trivial on the exchange and upper unipotents and on the block Weyl representative. The character transport of the stabilized Jacquet integrals therefore leaves their values unchanged. Twisting the Levi representation by `firstBlockPower` preserves the weak intertwining integral condition. Translating the right half-plane and rescaling the spectral variable by $q^{-u}$ gives `leviShahidiLocalCoefficient_twistFirst` with the original three measures.

When the first rank is smaller, this representation is the test representation in the JPSS equation. The unramified twist formula rescales its gamma factor by the same substitution. The second central character is unchanged, so `leviLocalCoefficientGammaComparison_twistFirst` transports the comparison with its sign intact.
