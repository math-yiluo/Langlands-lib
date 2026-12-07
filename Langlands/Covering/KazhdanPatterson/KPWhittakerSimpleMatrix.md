# The simple intertwiner on Jacquet functionals

Let \(P\) be a genuine principal series datum of the Kazhdan–Patterson cover of
\(\mathrm{GL}_{r+1}\), let \(g\) lift the simple transposition \(s_i\), and let
\(I\) be an intertwiner from the principal series of \(P\) to that of its Weyl
twist \(Q\) given by the convergent integral `HasKPIntertwiningIntegral` for the
inversion measure of an additive Haar measure \(\mu_F\) with
\(\mu_F(\{0\})=0\). Fix \(b\) in the covered torus, let \(b'\) be its conjugate
`torusPermutationConj σ hg b`, and let \(\gamma_t\) be the covered Gauss diagonal
`kpSimpleWhittakerGaussFactor`. The Jacquet functionals are those of the open-cell
localization `kpOpenCellLocalization` for a measure \(\mu\) on the split Whittaker
subgroup \(U\) that is left and right invariant and finite on compact sets.

## The cutoff integral

For a subset \(K'\) of \(U\) and a vector \(v\) of the inducing space of \(P\),
`kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b K' v` is
\[
\int_F \mathbf 1_{K'}\bigl(u_{\operatorname{rev}(i)}(t^{-1})\bigr)\,
\psi(t^{-1})\,\operatorname{ev}_{b'}\bigl(\rho_P(\gamma_t)\,v\bigr)\,d\mu_F(t),
\]
with integrand zero at \(t=0\). Here \(u_{\operatorname{rev}(i)}(x)\) is the root
element `kpWhittakerSimpleRoot σ D hn i.rev x` of \(U\), \(\rho_P\) is the
representation `kpBorelInducing` of the covered Borel subgroup on the inducing
space, and \(\operatorname{ev}_{b'}\) is `P.torusEvaluation b'`. Like any Bochner
integral, it is zero when the integrand is not integrable. The two theorems below
express values of Jacquet functionals through it.

## Test vectors

`integral_jacquetCellIntegrand_of_eq_indicator` is a general computation. If a
smooth induced function restricts on the cell \(w^{-1}U\) to \(v\) times the
indicator of a compact open subgroup \(K\) on which \(\theta\) is trivial, then its
open-cell integral against a linear form \(\ell\) is \(\mu(K)\,\ell(v)\).

`openOrbitJacquetFunctional_simpleIntertwining_testVector` takes such \(K\) and a
vector \(v\) of the inducing space of \(P\). It produces a test vector \(f\) on
which every Jacquet functional of \(P\) takes the value \(\mu(K)\,\ell(v)\). It also
produces a compact open subgroup \(B\) such that for every compact open
\(K'\supseteq B\) the Jacquet functional of \(Q\) at \(\operatorname{ev}_b\) on
\(If\) equals \(\mu(K)\) times the cutoff integral of \(v\) over \(K'\). The proof combines the stabilization of truncated
Jacquet integrals of \(If\) (`truncatedJacquetIntegral_eventually_eq_openOrbitJacquetFunctional`)
with the rank-one formula `kpTruncatedJacquetIntegral_simpleIntertwining` for the
lift `kpOpenCellRepresentative`. The cutoff \(B\) is enlarged to contain \(K\), so
that every \(K'\) contains the support of \(f\) on the open cell.

## The matrix row

`exists_kpSimpleWhittakerMatrix` assumes in addition that the inducing space of
\(P\) is finite dimensional and that \(\mu\) is positive on open sets. The
functional \(f\mapsto\Lambda^Q_{\operatorname{ev}_b}(If)\) is a Whittaker functional
on the principal series of \(P\), since \(I\) intertwines the actions of \(U\). So
by `exists_openOrbitJacquetFunctional_eq` it is the Jacquet functional
\(\Lambda^P_M\) of a linear form \(M\) on the inducing space of \(P\). Evaluating on
the test vectors and cancelling \(\mu(K)\neq0\) gives, for every \(v\) and every
sufficiently large compact open cutoff \(K'\), that \(M(v)\) is the cutoff integral
`kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b K' v`. So \(M\) is the row indexed by \(b\) of the matrix of \(I\) on Whittaker
functionals, written in the coordinates given by linear forms on the inducing
spaces.

## Provenance

This is the computation of the coefficients of a simple intertwining operator on
Whittaker functionals in the proof of Lemma I.3.3 of Kazhdan and Patterson,
*Metaplectic forms* (1984), §I.3, printed pp. 80–83, which evaluates
\(\lambda_\eta\circ I\) on the test vectors of Lemma I.3.1. The formalization
expresses the coefficients through the Jacquet functionals of the open-cell
localization and the truncated rank-one integral.
