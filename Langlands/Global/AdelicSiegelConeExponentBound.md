# Normalized exponents on Siegel cones

`StandardParabolicFamily.SiegelConeExponentBoundStatement` concerns a positive
point \(a\) of the Siegel torus. The logarithms of the simple roots in the
standard index \(J\) vanish at \(a\). For each complementary simple root
\(\alpha\), write \(x_\alpha\) for the logarithm of its absolute value at
\(a\). Fix a cone aperture \(\delta>0\). The cone hypotheses are \(x_\alpha\ge 0\) and
\(\delta x_\beta\le x_\alpha\) for all complementary roots \(\alpha,\beta\).
Given a finite set of coefficient vectors \(c\), each with \(c_\alpha\le 0\)
for all \(\alpha\) and \(c_\alpha<0\) for some \(\alpha\), the statement gives
a single \(\varepsilon>0\) for the whole cone.

`exists_siegelSplitPoint_halfModulus` maps \(a\) into the maximal split torus.
Functoriality of the logarithm makes the \(J\)-root logarithms vanish there
as well. Their positive character values are therefore one, so
`positiveTorusSplitComponent` represents the image of \(a\) by a point \(b\)
of the positive split component of the standard parabolic. At \(b\),
`halfModulus_eq_siegelSqrt_of_positiveSplitComponent` identifies the half
modulus with the square root of the Siegel modulus of \(a\).

For each coefficient vector the proof chooses a negative entry and takes
\(\kappa>0\) to be the least magnitude among the chosen entries. The other
summands are nonpositive. If the chosen entry for \(c\) is at \(\alpha\),
then

\[
\sum_\gamma c_\gamma x_\gamma
   \le c_\alpha x_\alpha
   \le -\kappa x_\alpha
   \le -\kappa\delta x_\beta
   \qquad \text{for every complementary }\beta.
\]

The empty set of vectors permits any positive rate. The theorem
`siegelConeExponentBound` applies this inequality when the real pairing of a
normalized parameter at \(b\) is equal to the displayed sum. The norm of
its character value is the exponential of that real pairing. Adding the
half-modulus parameter multiplies the character value by the half modulus,
giving the bound \(\delta_{\mathrm{Siegel}}(a)^{1/2}
\exp(-\varepsilon x_\beta)\) with \(\varepsilon=\kappa\delta\).

This is the numerical exponent bound used in Delorme's proof of Lemma 5.1,
expressed with comparable simple-root logarithms. The coefficient vectors
and the formula for the real pairing are inputs of the statement. In the
Eisenstein application those inputs come from the normalized exponent
description in Delorme (4.4) and Lapid's finiteness and sign bounds.

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, equation (4.4), p. 17, and the proof of Lemma 5.1, pp. 18–19.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), Lemma 6 and Corollary 2,
  pp. 322–323.
