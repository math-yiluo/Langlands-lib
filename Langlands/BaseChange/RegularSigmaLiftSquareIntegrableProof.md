# Square-integrability of a generic unitarizable regular σ-descent

The theorem `Langlands.BaseChange.regularSigmaLiftSquareIntegrable` proves
`RegularSigmaLiftSquareIntegrableStatement.{u, v, uV, uW}`. For a cyclic extension `E/F`
of nonarchimedean local fields of characteristic zero, a generic unitarizable representation
of `GL_{r+1}(F)` that satisfies the regular σ-lift identity with a σ-discrete series of
`GL_{r+1}(E)` is square-integrable modulo the center. The universes of `F`, `E` and the two
representation spaces are independent.

The Lean proof applies `regularSigmaLiftSquareIntegrableFromEllipticNonvanishing` to
`sigmaDiscreteEllipticNonvanishing`. The latter theorem supplies a test function supported
on the σ-elliptic set whose twisted trace on the σ-discrete series is nonzero. This is the
test-function form of Arthur–Clozel (1989), Chapter 1, Lemma 2.12(i), printed p. 19, and
Henniart–Lemaire (2011), II.5.14, Corollaire 2, printed p. 117.

The reduction transfers the test function to one supported on the regular elliptic set over
`F` and cuts its support to matrices with norm determinant. The cutoff preserves concordance,
so the regular σ-lift identity gives a nonzero ordinary trace on this elliptic test function.
The vanishing of the elliptic character for generic representations that are not essentially
square-integrable then gives essential square-integrability. Unitarizability forces the real
determinant exponent to be zero. These steps implement the elliptic character argument in the
proof of Henniart–Lemaire II.4.8, printed pp. 90–91, with the ordinary elliptic criterion
corresponding to Arthur–Clozel, Chapter 1, Lemma 2.11, printed pp. 18–19.
