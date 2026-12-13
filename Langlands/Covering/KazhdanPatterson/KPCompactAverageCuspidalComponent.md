# Compact averages and cuspidal components

`KPCompactAverageCuspidalComponentStatement` is a detection principle for one smooth metaplectic form \(\phi\) in positive rank on a Kazhdan–Patterson cover with finite coefficient group. Let \(B\) be any compact subgroup with normalized Haar measure. Fix a block shape \(P\). Assume that the right averages
\[
  A_a\phi(g)=\int_B a(b)\phi(gb)\,db
\]
have vanishing cuspidal component along \(P\) for all continuous weights \(a\) whose left translates span a finite-dimensional space. Then \(\phi\) has vanishing cuspidal component along \(P\) in the sense of `KPHasVanishingCuspidalComponent`.

## Proof

The estimate `exists_kpCompactTranslateBound` applies the uniform moderate growth hypothesis at the unit of the enveloping algebra. Its derivative acts as the identity, by evaluating an archimedean slice at one. Submultiplicativity of the adelic matrix height and its boundedness on the projection of \(B\) now give
\[
  |\phi(gb)|\le C H(p(g))^N
\]
with \(C,N\) independent of \(b\). By `kpCompactAverage_moderateGrowth`, each compact average with a continuous weight is continuous and satisfies the same estimate with an extra factor \(\|a\|_\infty\). This uses continuity of compact kernel averages and the norm bound for an integral against a probability measure.

For `kpCompactAverageCuspidalComponent`, fix a Haar measure on the cover, a fundamental domain, and a cuspidal test with the required height moments. Its pseudo-Eisenstein series \(\theta\) is measurable by countability of the rational group. Its norm is bounded in the extended nonnegative reals by the sum of absolute values defining the moments. Thus the product of the polynomial bound above with \(|\theta|\) is integrable on the domain. Apply `integral_mul_eq_zero_of_finiteWeightAverages` to this majorant and the restricted measure. The assumed vanishing supplies all the required averaged integral identities. The result gives both integrability of the original pairing and its vanishing.
