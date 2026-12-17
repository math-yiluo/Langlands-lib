# Pair factors in the left rectangle

`PinnedFactorsStatement` isolates the scalar normalization in the left
rectangle of AGIKMS, Theorem 3.4.2, pp. 71–72. It is derived from the
ordered pair convention for general linear groups and the simultaneous
conjugation of the two factors as in §2.4, pp. 42–44. It uses the
Rankin–Selberg normalization in `NormalizedIntertwining.NormalizingFactor`.

Let \(c\) be a continuous field involution fixing the additive character
\(\psi\). The self-dual measure for \(\psi\) is the same throughout. Write
\(\theta\pi\) for pullback by the pinned conjugate inverse transpose. For
positive ranks and irreducible admissible tempered \(\pi,\tau\), the first
assertion transports the epsilon monomial of
\(\pi\times\tau^\vee\) to that of
\(\theta\tau\times(\theta\pi)^\vee\). Both the coefficient and the integral
exponent of the monomial are unchanged. The order of the factors matters
here. Up to inner conjugation the inverse transpose gives the dual, so the
new pair comes from interchanging the factors and applying the common
field involution. Fixing the character removes a possible change of
additive character in the epsilon factor.

For a list of such blocks, `thetaPairs` sends a table \(f\) to
\((i,j)\mapsto f(rj,ri)\), where \(r\) reverses the indices. The second
assertion transports both the pair L-polynomials and the epsilon monomials
on the inversions of \(\sigma\) to those of \(r\sigma r\). Indeed
\((i,j)\mapsto(rj,ri)\) bijects the two inversion sets and the transformed
parameter difference is \(-s_{ri}+s_{rj}\). Thus the two finite products
forming the numerator and denominator of the normalizing factor agree
separately at every parameter, including their zeros. This formulation
allows the cleared identities of rational families to be compared before
specialization.
