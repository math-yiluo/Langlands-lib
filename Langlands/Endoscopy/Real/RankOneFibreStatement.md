# The extension fibre of an invariant character

The model treats the case where the connected component label group is trivial. This is the component calculation for a stable split binary parameter. Its motivation is the containment and twist comparison of Kaletha–Mezo, arXiv:2605.06922v1, §5.2, equation (5.2.5), and the outer coset trace in §6.1, equation (6.1.1), as used in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 196–197. The construction is elementary and does not identify a geometric normalization of transfer.

## Construction and statement

Let \(\xi\) be an invariant continuous character on \(G\) with \(\xi^2=1\). The discrete group \(A\) acting on \(G\) has exponent dividing two. Let \(q:C\simeq A\) identify the full component quotient with the acting group and let \(p:D\to C\) be any surjection. The parameter \(l\) runs over the scalar extensions to \(C\) of the trivial character on \(\ker q\). In `lineFibre`, the refined label on \(D\) is the line of \(l\circ p\). The corresponding Hilbert representation sends
\[
 (g,a)\longmapsto \xi(g)l(q^{-1}(a)).
\]
`extendLine` constructs this character by the semidirect product universal property. Its continuity follows from the two continuous projections and discreteness of \(A\).

`RankOneFibreStatement` asserts `RefinedFibre.IsCorrespondence` for these particular representatives. This includes unitary irreducibility, containment, injectivity on both sides, exhaustion of the refined labels containing the kernel character and twist equivariance. It also asserts that for every label, every refined element \(r\), and every correction character \(\epsilon\) of \(A\), the integrated weighted trace on the component \(a=q(p(r))^{-1}\) is
\[
 \epsilon(a)\int_H f(h)\xi(h)\,d\mu(h).
\]
The sole integrability condition is on the scalar integrand. The measure may be any Borel measure on the chosen subgroup. The correction multiplies the Hilbert action, leaving the refined label fixed. For the trivial correction the trivial label gives the extension acting trivially on the component subgroup. This module states the combined assertion without proving the correspondence.

## Proofs in this module

`characterLine` uses `HilbertRepresentation.ofCharacter`. Every subspace of the line is zero or the whole space. For an exponent two character the action is by signs, hence unitary. `characterLine_trace` exhibits the integrated operator as the scalar integral times the identity. It is trace class by finite dimensionality, and its trace is computed in the orthonormal basis with entry one. Pulling the vector outside the integral proves the required vectorwise identity.

`scalar_dual_character` uses the dual character formula at the inverse and the trace of the identity on a line. `lineFibre_operator` then cancels \(l(p(r))\) against the action at the inverse component, leaving precisely \(\epsilon(a)\) times the identity. For the remaining label exhaustion, `RefinedIrreducibleLabelStatement` formulates the needed inflation criterion.
