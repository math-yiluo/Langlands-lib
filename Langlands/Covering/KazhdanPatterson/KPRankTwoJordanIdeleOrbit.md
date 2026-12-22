# The Jordan orbital measure in idèle coordinates

Let $N$ be the determinant-norm-one adelic group in rank two, $Z$ the Jordan centralizer, $K$ the standard compact subgroup inside $N$, and $a(t)$ the diagonal section of the lower to upper ratio. Define `jordanIdeleOrbit` by $(t,k)\mapsto Za(t)k$ and `jordanIdeleMeasure` by $|t|\,d^\times t$.

For common centralizer measures, `jordanOrbital_eq_map` identifies the compatible orbital measure with the pushforward of
$$
c\,|t|\,d^\times t\,dk,
$$
where $c>0$ depends on the measures. `jordanOrbital_integral` gives integrability of the pulled-back function and the integral identity with one constant for all integrable complex tests on $Z\backslash N$.

The determinant norm is trivial on the standard compact group, so the standard Iwasawa factorization restricts to $N$. Commutativity of $Z$ makes the right invariant centralizer measure left Haar as well. The Borel measure in `KPRankTwoJordanBorelHaar` and the change of order in `KPRankTwoJordanCentralizerHaar` supply the hypotheses of `exists_eq_smul_sectionQuotientMap`. Removing the positive scalar and integrating against the resulting image measure gives the formula for tests.
