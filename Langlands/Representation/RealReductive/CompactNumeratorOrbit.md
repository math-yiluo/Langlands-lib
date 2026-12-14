# The finite compact Weyl numerator as a signed orbit

Let $E$ be a finite-dimensional representation of the compact group with
compatible differential irreducible as a compact Lie algebra representation.
For a connected ambient group with compact Cartan, let $C$ be the compact
positive roots, $r$ their half sum, $\nu$ a dominant integral highest weight
of $E$, and $\beta_i$ the weights in a weight basis. The theorem
`compactNumerator_eq_signed` proves the formal identity

$$
\prod_{\alpha\in C}(1-e^{-\alpha})\sum_i e^{\beta_i}
 =\sum_{s\in W} \det(s) e^{s(\nu+r)-r}
$$

in the complex group algebra of weights. The right side is
`compactSignedNumerator`, with the sign given by the determinant of the real
Cartan action of the compact Weyl quotient.

The proof uses the coefficient calculation from `CompactNumeratorCharacter`.
First, any two nonzero highest vectors of the same weight can be matched by
an equivariant automorphism. An eigenspace of the automorphism is nonzero and
invariant, hence the whole representation. Thus each nonzero highest space is
a line. Second, if there were distinct dominant integral highest weights
$\nu,\mu$, the upper bound on weights from the highest vector at $\mu$ would
give $(\nu+r,\nu)\leq(\nu+r,\mu)$. The shifted norm inequality then gives
$\|\nu+r\|^2<\|\mu+r\|^2$. Interchanging the weights contradicts this.

Dominant numerator coefficients count highest vectors, so the sole nonzero
dominant integral coefficient is one. Integrality of the support follows from
integrality of the weights and roots. Reflection invariance of the weight
multiplicities gives shifted alternation of the numerator. The signed orbit
criterion of `CompactCartanShiftedAlternation` now applies.
