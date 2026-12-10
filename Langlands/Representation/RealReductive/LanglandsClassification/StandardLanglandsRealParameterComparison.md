# Real parameter comparison for standard Langlands data

Let two Langlands data \((P,\sigma,\nu)\) and \((P',\sigma',\nu')\) in
standard position relative to a minimal pair \(P_0\) have a common
irreducible quotient. Write \(B\) for the trace form and let \(a\) and
\(a'\) be the trace-form duals of their real parameters in their
respective split parts.
`StandardLanglandsRealParameterComparisonStatement` gives \(a=a'\) in the
ambient algebra, assuming basic induction, the scalar opposite
intertwiner and coefficient limit, and the closed minimal chamber growth
bound. It also assumes that each vector is strictly positive on its own
parabolic roots and lies in the closed minimal chamber, and that
\(\rho_P(a)=\rho_{P_0}(a)\) and \(\rho_{P'}(a')=\rho_{P_0}(a')\).

The comparison follows the argument of Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
second edition (2000), IV.4.8–4.9, pp. 85–87. It uses a single ray for each
datum. The shared coefficient lemma supplies a matrix coefficient of the
second induction whose normalized limit along \(\exp(ta)m\) is nonzero
for some \(m\) in the zero Levi subgroup of \(P\). The real exponent of
this limit is \(B(a,a)-\rho_P(a)\). The upper bound on the same ray for the
second induction has exponent \(B(a',a)-\rho_{P_0}(a)+\varepsilon\) for
every \(\varepsilon>0\). The two half-sums cancel, giving
\(B(a,a)\le B(a',a)\) as \(\varepsilon\) tends to zero.

The same comparison with the data interchanged gives
\(B(a',a')\le B(a,a')\). Bilinearity then gives
\(B(a-a',a-a')\le 0\). The difference belongs to the minimal split part,
where the trace form is positive on every nonzero vector, so it vanishes.
