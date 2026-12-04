# Enveloping adjunction for a sampled single-truncation pairing

The module `Langlands.Global.AdelicNormOneTruncationSampledAdjoint` (namespace
`Langlands.Global.ArthurTruncation`) has the setting of
`Langlands.Global.AdelicNormOneTruncationRightOrbitDerivative`: a connected reductive group
\(G\) over a number field \(F\), smooth of relative dimension \(d\), with the commutator calculus
hypothesis, the data defining Arthur's truncation \(\Lambda^{T}\) for the minimal parabolic, a
closed matrix representation \(\rho\) of positive size measuring growth, and a norm-one Lie
atlas. \(U\) is the complexified enveloping algebra of \(G(F_\infty)\), acting on
`FinitePlotSmoothRationalFunctions` by right differentiation, and \(z \mapsto z^{*}\)
(`adelicEnvelopingAdjoint`) is its Hermitian adjoint: the conjugate-linear anti-automorphism
with \(X^{*} = -X\) for real tangent vectors \(X\). For \(T \in \mathfrak a_0\) write
\[
  \langle f, g\rangle_{T} = \int_{G(F)\backslash G(\mathbb A)^1} \Lambda^{T}f\,\bar g\,d\mu .
\]

## Statements

`normOneSingleTruncationPairingSesquilinear`. For \(T\), \(f\), \(g\) such that every kernel
\(\Lambda^{T}(af)\,\overline{bg}\), \(a, b \in U\), is integrable, the map
\((a,b) \mapsto \langle af, bg\rangle_{T}\) as a complex-linear map in \(a\) with values in
conjugate-linear forms in \(b\). `normOneSingleTruncationPairingSesquilinear_apply` records its
value.

`exists_normOneSingleTruncation_sampledAdjoint`. There is a constant \(c\) with the following
property. Let \(I\) be a finite set, \(w : I \to \mathbb C\) weights and \(T_j\), \(j \in I\),
truncation parameters with \(\langle\alpha, T_j\rangle > c\) for every simple root \(\alpha\).
Let \(f, g\) have uniform polynomial growth (`HasAdelicUniformPolynomialGrowth`), and assume
that for all \(a, b \in U\) and \(s \in G(F_\infty)\)
\[
  \sum_j w_j \langle R(s)(af), R(s)(bg)\rangle_{T_j} = \sum_j w_j \langle af, bg\rangle_{T_j},
\]
where \(R(s)\) is right translation by \(s\). Then for every \(z \in U\)
\[
  \sum_j w_j \langle zf, g\rangle_{T_j} = \sum_j w_j \langle f, z^{*}g\rangle_{T_j}.
\]

## Proof

Sesquilinearity: additivity in \(a\) uses additivity of the truncation on continuous left
\(G(F)\)-invariant functions (`truncation_finsetSum` for two summands) and of the integral;
homogeneity in \(a\) uses `truncation_const_mul`; additivity and conjugate homogeneity in \(b\)
are pointwise.

For the adjunction, take the constant \(c\) of
`exists_hasDerivAt_normOneSingleTruncationPairing_rightOrbit`. Uniform polynomial growth
passes to \(af\) and \(bg\) (`HasAdelicUniformPolynomialGrowth.envelopingAction`), so that
theorem gives, for every real direction \(X\), a curve \(k_t\) with \(k_0 = 1\), integrability of
all kernels \(\Lambda^{T_j}(af)\,\overline{bg}\), and the derivative at \(t = 0\) of
\(t \mapsto \langle R(k_t)(af), R(k_t)(bg)\rangle_{T_j}\), namely
\(\langle Xaf, bg\rangle_{T_j} + \langle af, Xbg\rangle_{T_j}\). The weighted sum of these
functions of \(t\) is constant by the hypothesis. The abstract statement
`adelicEnvelopingSesquilinearAdjoint_of_sampledTranslation` of
`Langlands.Global.AdelicEnvelopingSesquilinearAdjoint` turns this into
\(\sum_j w_j B_j(za, b) = \sum_j w_j B_j(a, z^{*}b)\) for the sesquilinear maps
\(B_j = \langle \cdot f, \cdot g\rangle_{T_j}\) and all \(z, a, b\); the case \(a = b = 1\) is the
statement.

## Provenance

This is the classical argument that invariance of a sesquilinear pairing under the
simultaneous right action of \(G(F_\infty)\) makes it skew-adjoint for real Lie algebra
elements, and hence adjoint for \(z \mapsto z^{*}\) on the enveloping algebra. Here it is applied
to finite linear combinations of truncated pairings, an internal step toward the adjointness of
the centre of the Levi enveloping algebra for Lapid's regularized integral.
