# Passing from splitting to Whittaker orbital weights

`Langlands.Endoscopy.Tempered.whittakerRay` proves `WhittakerRayStatement`.
It uses the numerical argument of AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.3–5,
pp. 185–195, on the original row of quotient integrals.

First consider any replacement of weights with the original weights equal
to $c$ times the replacements. A regular slice for the replacement row
provides a compact open patch, an incident term, a normalizing scalar $a$
and a nonzero mass. The same data work in the original row. Its incident
weight becomes $c(\Lambda(r)a)=(c\Lambda(r))a$, and both the quotient
volume and the condition that the other orbits miss the patch are unchanged.
Factoring $c$ out of the finite sum of distributions also proves the ray
identity after precomposition by dilation and multiplication by the common
discriminant power.

`torusSpectrum` identifies each spectral Tate product with the corresponding
Cartan line product. Its comparison of weights gives $W_j=e S_j$ with
$S_j\ne0$. The residual weights commute with $e$, so the preceding
argument applies with $c=e$. Choose the term supplied by the splitting
slice at $r_0$. The nonvanishing and comparison at this term allow
`classicalMatrixWeil` to construct the auxiliary Weil data. By the assumed
$\Lambda(r_0)=1$, the new coefficient is $e=W_j/S_j$. The two Kottwitz
identities now give the Fourier cancellation by `weilTransfer`.

Finally `regularRay` applies to the original row using the transported
regular slices and the stated analytic hypotheses. This yields the limit
for every Schwartz–Bruhat test with the same coefficients.
