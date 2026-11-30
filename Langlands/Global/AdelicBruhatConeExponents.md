# Real cone coefficients of proper-source Bruhat labels

`HasNegativeRelativeExponentCoefficients` expresses the square-integrability
sign condition for a normalized source exponent. On the split component
of the source intersection, its real part is a linear combination of
the omitted inducing-Levi simple roots with strictly negative
coefficients. The equality is after restriction to that split component.

`exists_cone_coefficients_targetSplitWeylParameter` carries that equality
to the full target. The real part of the Weyl slope at an imaginary
parameter vanishes. The real part of the transported source exponent is
evaluated at the matching torus point by `bruhatSplitLogPairing`.
The kernel of restriction to the source split component is the span of
the source-intersection simple roots. Under the same Weyl action these
roots belong to the positive monoid of the target Levi, by the
cocharacter criterion for the Coxeter intersection. Their logarithms
vanish on the full target split component. The weighted sum of omitted
source roots therefore has the same evaluation as the transported real
part.

`bruhatStrictRootCoefficient` expresses this weighted sum on the target
simple roots. Removing the zero Levi-root logarithms gives coefficients
on the complementary roots, all nonpositive and at least one strictly
negative. The coefficients are independent of the imaginary parameter
and the point. This is the real coefficient computation for the
proper-source labels of Lapid (13) and Delorme (4.4).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), (13), Lemma 6 and
  Corollary 2, pp. 322–323.
- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, (4.4), p. 17, and the proof of Lemma 5.1, pp. 18–19.
