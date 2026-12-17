# Kottwitz's regular-support Lefschetz–automorphic trace identity

The proof applies `cmHarrisKottwitzRegularSupportLefschetzTraceReduction` at
universe levels `wS` and `wR`. For the same datum and small level,
`cmHarrisKottwitzRegularSupportLefschetzGeometricSide` supplies the exceptional
primes and identifies the embedded Lefschetz number with the geometric value
times the Hasse-kernel cardinality. For each complex algebra structure on the
coefficient field, the proof installs the structure locally to apply
`KottwitzReal.regularCentreProjection`. The reduction uses the resulting real
test in both trace formulas. The argument works for every nonempty family of
real tests and every positive integer `N` satisfying the orbital and trace
conditions of the statement.

The arguments of `cmHarrisKottwitzRegularSupportLefschetzAutomorphicTrace`
are precisely the quantifiers of
`CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement`.
Exposing the implicit arguments of the fixed-datum theorem therefore gives the
every-datum theorem at the same two universe levels.

The comparison follows Robert E. Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Inventiones Mathematicae 108
(1992), Lemma 3.2 and formulas (5.2)–(5.3), pp. 659 and 663.
