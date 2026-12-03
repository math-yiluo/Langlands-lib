# Mixed enveloping pairings on the norm-one rational quotient

Fix a number field \(F\), an affine group \(G\) locally of finite type and
its compatible standard parabolic family, which supplies connected
reductivity. The statement takes the closed matrix embedding, the smooth
archimedean structure and differential commutator, and a maximal compact
with Iwasawa coverage for the minimal standard parabolic. Let \(f,g\) be
smooth rational-invariant adelic functions, represented by
`FinitePlotSmoothRationalFunctions`. Suppose every archimedean derivative
word of \(f\) has rapid logarithmic decay, with the half-modulus factor,
on every norm-one Siegel set. Suppose \(g\) satisfies
`IsLogSquareIntegrableAutomorphicForm`. In particular it has the stated
automorphy and unitary split-centre character, and the form itself is in
\(L^2\) on the full rational quotient after division by some power of its
quotient logarithmic height. In this hypothesis the form is evaluated on
the chosen representative of each coset, and rational invariance makes
its value independent of the representative.

`normOneMixedPairingIntegrability` proves that \((u f)\overline{(v g)}\)
is absolutely integrable for every pair of actual archimedean complex
enveloping operators \(u,v\). The product is restricted by
`normOnePairingSlice 1`, which descends evaluation of the functions to the
norm-one rational quotient, and uses the quotient Haar measure.

For derivative words the proof applies `normOneSiegelPairing` to a constant
family. On a given Siegel set the derivative of \(g\) is bounded by the
half-modulus times a logarithmic height power of degree \(k\), by
`logSquareIntegrableSiegelDerivativeBounds`. Applying rapid decay at degree
\(k+e\) to the derivative of \(f\), then multiplying the two bounds, gives
the modulus times the inverse height power of degree \(e\). The two
square roots multiply to the modulus. This is the integrable majorant
criterion in `normOneSiegelPairing`. The derivative words span the
complex enveloping algebra, so linearity in the first factor and conjugate
linearity in the second extend the integrability to arbitrary operators.

The derivative growth bound is the implication from weighted square
integrability in P. Delorme, *On the spectral theorem of Langlands*,
Advances in Mathematics 426 (2023), 109107, Proposition 3.5 and Lemma 3.2.
The product estimate is a consequence of that bound and of the rapid
decay hypothesis. It supplies the mixed absolute convergence needed for
the integration by parts in Lemma 7.4, journal pp. 31–32. The derivative
growth bounds are on journal pp. 11–12.
