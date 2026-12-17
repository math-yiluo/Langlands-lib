# Segment polynomials and actual products of special quotients

For a multisegment $a$, `variablesOf a` is its monomial with repetitions.
`specialAt T j` evaluates each variable at its special quotient in the
normalized induction ring and projects to the rank $j$ part. For a
`SegmentProductDatum` of rank $n$ with segment heads, `specialAt_induced`
identifies this evaluation in rank $n$ with the actual induced class.
The proof applies `gradedInclusion_induced_eq_prod_gradedSegmentSpecial`
from `Aubert.LanglandsHeadDuality`, and the component map cancels the
homogeneous inclusion. The ring laws and binary exactness are supplied
by `Aubert.gradedInductionRingLaws` and `Aubert.binaryProductExactness`.

Fix a segment $\Delta$ of length at least two and cuspidal rank $d$.
Write $u$ for `interiorOf Δ`, the singleton multisegment formed by
removing both ends, or the empty multisegment if the length is two.
`expansion_of_segment_products` concerns two actual finite-length
induced products of segment heads whose multisegments are
$a+k\{\Delta\}$ and $a+ku$. Every member of $a$ must differ from
$\Delta$ at its base and at its last member. The remaining hypothesis
is the following one-step identity for every polynomial $z$ and every
rank $j$, with $P_j$ denoting `specialAt`.

$$
 D_j P_{d+j+d}(z) = P_j(\partial_{\mathrm{base}(\Delta)}
                        \partial_{\mathrm{last}(\Delta)} z).
$$

Here $D_j$ is `ordinaryDerivative` for the prescribed involution data
and test representation. The proof derives $n=m+2dk$ from the two
degrees, proves that the residual monomial is killed by both derivations,
and applies `factor_ends` and `Ends.expansion`. Thus `EndpointExpansion`
holds for the two induced classes. In particular `EndpointExpansion.top`
gives the multiplicity $(k!)^2$ for ordinary integral powers and
`EndpointExpansion.above` gives zero in higher orders.

The calculation is motivated by the repeated block in Atobe–Gan–Ichino–
Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.3 before
Lemma C.3.1. The polynomial comparison with Jacquet restriction is
assumed. No irreducibility of these induced products is asserted.
