# Open-chamber coefficient limit

`TemperedOppositeCoefficientLimitStatement` concerns an inner-type real
reductive group and open-chamber Langlands data \((P,\sigma,\nu)\). The
Hilbert norm of the normalized induction \(\pi\) uses probability Haar measure
on the maximal compact subgroup \(K\). The statement chooses a Haar measure
\(\mu\) on the opposite radical \(\overline N\) by requiring

\[
\int_{\overline N} e^{-2\rho(H_P(\bar n))}\,d\mu(\bar n)=1.
\]

Here \(H_P(g)\) is the split logarithm of the parabolic factor in a
factorization \(g=kp\). The compact ambiguity in \(p\) lies in the zero
Levi and has split logarithm zero.

Write \(\iota\) for the embedding of smooth sections into the Hilbert
induction. For smooth sections \(F_1,F_2\) representing Harish-Chandra vectors,
\(m\) in the zero Levi, and \(H\) strictly positive on all positive restricted
roots, the statement gives the limit as \(t\to+\infty\)

\[
e^{(\rho-\nu)(tH)}
  \big\langle \iota F_2,\ \pi(\exp(tH)m)\iota F_1\big\rangle
\ \longrightarrow\
  \int_{\overline N}\big\langle F_2(1),\
      F_1(m^{-1}\bar n)\big\rangle\,d\mu(\bar n).
\]

The scalar integrand is absolutely integrable. The integrand at \(m=1\)
pairs the first section with the \(K\cap M\)-finite value \(F_2(1)\). For
general \(m\), the first section is translated by \(m\) before taking the
ray limit, so its value at \(\bar n\) is \(F_1(m^{-1}\bar n)\).

Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.4.1 and
IV.4.4(1), printed p. 84, give the Haar normalization and the limit.
Wallach, *Real Reductive Groups I* (1988), §§5.3.1 and 5.3.4,
printed pp. 144 and 146–147, gives scalar absolute convergence and the
ray limit with a smooth first section, which also applies after translation.
Inversion converts their parabolic-compact factorization to the
compact-parabolic convention and negates its split logarithm. The order of
the inner product arguments uses linearity in the second argument. A
strictly positive ray eventually lies away from the chamber walls. Any
split central part of the ray contributes a scalar to the coefficient that
cancels in its normalization.
