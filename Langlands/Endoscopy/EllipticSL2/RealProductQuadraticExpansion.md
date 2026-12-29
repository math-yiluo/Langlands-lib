# Quadratic orbital expansions

This is an internal consequence of the corrected comparison in
`RealProductQuadraticComparison`, the finite normalization criterion in
`RealProductQuadraticCorrection` and the formulas in `RealProductQuadraticSums`.
It identifies both restrictions of a joint functional **before** imposing
any relation between the singular coefficients.

For a finite combination \(b\) of regular rational rows, `quadraticExpansion`
adds the evaluation of \(b\) on `quadraticRows` to `quadraticValues`.
The latter contains the source coefficients \(p_{j,e}\) for signed Jordan
orbits and the target masses \(c_k\), each supported on finitely many local
rows. `quadraticExpansion_iff` proves that this functional is interpolable
by the regular rows exactly when the singular part is. For each finite list
of tests one adds or subtracts \(b\) from the interpolating coefficients.
In particular the measured criterion of
`finiteOrbitInterpolation_measured_iff` applies unchanged under its hypotheses.

## Removing the lifts

Suppose \(K\) is totally real and \(r\) lists all real places once, with
nonempty finite index set. The radicand is nonsquare globally and at each
of these places. Use continuous torus characters \(\theta_i\) with
\(\theta_i(-1)=-1\). Assume `FiniteNormalization` for the Hecke character
\(\xi\) of \(K(\sqrt d)\) on a neighbourhood of a finite tuple. The squares
of the finite products on all lifts of regular samples in that neighbourhood
agree with the products of the \(\theta_i\) there.

`correction_cancel` uses `quadraticSampleComparison_finite_iff` and
`polarProduct_cancel` to prove cancellation on every principal lift.
`quadraticRows_compare` applies `corrected_rows_eq` using smoothness,
the real χ-data condition and the root parameter identity of `polarFamily`.
`quadraticValues_compare` applies `corrected_values_eq` and cancels the
finite product against its inverse on each mass separately. Thus precomposing
the auxiliary formulas by `principalTestEquiv` gives exactly the genuine
formulas. For the singular comparison alone the sign hypothesis is unnecessary.

Require the principal samples \(X(v)\) to project to \(v\) after the Hilbert
map and real localization. Write \(y\) for the finite Schwartz–Bruhat test
and \(y_v\) for its sample at a rational row \(v\).

* `quadraticExpansion_source` gives `sourceExpansion` on any real group
  tuple \(f\) paired with \(y\). The regular term is the sum of \(b_v y_v\)
  times the product of ordinary `regularTransfer` values. The singular term
  is `orbitalSum` with coefficients `finiteDistribution` of \(p_{j,e}\)
  on \(y\). The proof uses `root_eq` and unit principal weight. Here the
  real group measures \(\mu_i\) are Borel Haar, each \(u_i\) is a nonnorm
  and `CompatibleOrbits` holds with \(dt_i,\nu_i\) at every regular point.
* `quadraticExpansion_target` gives `torusExpansion` on `auxiliaryTuple`
  of an arbitrary ordinary torus tuple \(g\) paired with \(y\). Assume
  \(x_k\) projects to \(z_{\pi(k)}\). The regular term evaluates \(g\)
  at the real components of \(v\) with coefficient \(b_v y_v\). The
  singular term evaluates it at \(z_{\pi(k)}\) with coefficient
  `finiteDistribution` of \(c_k\) on \(y\), summed over \(k\).
  The proof uses `read_transport`, projection and unit principal weight.
  This calculation requires no compatibility of regular orbit measures.

Both expressions are independent of the auxiliary scales, the projecting
lifts and the normalized Hecke character. They retain their specified
regular and singular coefficients. No decomposition of adelic orbital
integrals is asserted.
