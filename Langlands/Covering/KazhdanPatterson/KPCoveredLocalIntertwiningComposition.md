# Length-additive composition in a local central cover

`KPCoveredLocalIntertwiningCompositionStatement` gives the composition identity
for absolutely convergent integrals on the upper-unipotent inversion
coordinates of a local central cover of \(\mathrm{GL}_r(F)\). The kernel is
killed by \(n\), whose image in \(F\) is nonzero. A homomorphism from the local
cover into the group of evaluation allows the formula to be applied to a
local insertion in an adelic cover. The coordinate measure is the product
of copies of a sigma-finite additive translation-invariant measure on \(F\).

For a length-additive product \(w_1w_2\), the coordinate map used in the proof
sends \((a_2,a_1)\) to \(w_1a_2w_1^{-1}a_1\) and preserves the product measures.
Conjugation compatibility of the upper-unipotent splitting lifts this equality
to the cover. `KPCoveredLocalInversionArgumentMultiplicationStatement` gives
the pointwise equality of the lifted arguments under this coordinate map.
Fubini's theorem then expresses the integral using the inverse Weyl lifts
in the order \(b_2b_1\), with the integral for \(w_2\) taken first.

The composition is the inversion-coordinate form of Kazhdan–Patterson,
*Metaplectic forms* (1984), Proposition I.2.3(a). The proof uses
`inversionProduct_measurePreserving` and `conj_glUpperUnipotentSplitting`.
