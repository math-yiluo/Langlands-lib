# Orbital comparison for Hecke norm pullbacks

Choose a finite family of distinct real places of a number field \(K\)
at which the radicand \(d\) has nonsquare image. Let \(\psi\) be a
Hecke character of \(K\). The auxiliary characters are the smooth
`heckeReal` norm pullbacks. Write \(C(x)\) for `heckeComplement ψ r x`,
the product on the norm of \(x\) over all finite and all unselected
infinite places. This module applies `hecke_product` to the sampled
orbital comparison in `RealProductFiniteComparison`.

## Exact equality

`heckeComparison` changes the genuine real target test to its auxiliary
counterpart by `compare`. It leaves the group tests and the finite
Schwartz–Bruhat test on the coordinates at \(S\) unchanged.

* Use a family \(X\) of quadratic units indexed by the real projections
  of the regular global samples in a finite coordinate window \(W\).
  For each selected place use \(\chi_i\) satisfying `IsChi` and a torus
  character \(\theta_i\) cancelling the root parameter of \(\chi_i\)
  after pullback by the Hilbert map. `hecke_rows_eq` gives equality of
  the transported auxiliary rows with the genuine rows when the
  auxiliary finite sample is multiplied by \(C(X_v)\). In the two
  branches `auxiliary_eq` and `read_compare` supply the real comparison
  factor. `cancel_hecke` cancels it with \(C(X_v)\).
* For prescribed principal lifts \(x_k\), `heckeMass` multiplies each
  finitely supported family \(c_k\) of point masses by \(C(x_k)\).
  The group coefficients \(p_{j,e}\) at the singular tuples \(z_j\)
  with vanishing imaginary parts and measures \(A\) stay unchanged.
  `hecke_values_eq` proves equality of prescribed values by linearity
  of the finite distributions and the same cancellation on each lift.

These equalities use the same principal pairs on both sides. They do
not require a projection hypothesis on the chosen units.
`hecke_interpolation_iff` permits different lifts on the genuine side
with the same selected real Hilbert images, separately for the sampled
and prescribed families. Indeed `principal_roots_congr` identifies the
root sections by compatibility of the Hilbert map with extension of
scalars. Transporting interpolation through the test equivalence then
gives the assertion.

## Measured criterion

For `hecke_measured_iff` the real family is nonempty, \(d\) is nonsquare
over \(K\), and \(W\) is open. The \(z_j\) form a finite injective
family. Require \(X_v\) to project to \(v\), and \(x_k\) to project to
\(z_{\pi(k)}\), at the selected real places. Use non-norm representatives
\(u_i\) and regular orbital measures compatible with Haar measures
\(\mu_i\) on the groups and measures \(dt_i\) on the tori. With the
character conditions above, compensated auxiliary interpolation holds
if and only if for each finite tuple \(w\)
\[
 (p_{j,e}(w))_{j,e}
 =\operatorname{weights}_{z,A}
   \left(\operatorname{factors}(\mu,dt,\mathrm{realLambda}\circ a,t),
   \left(\sum_{\pi(k)=j}c_k(w)\right)_j\right).
\]
The proof applies `finite_genuine_iff` after transport. Each section
weight is one by `principal_weight`. This is an interpolation result
for the selected real orbital rows coupled to finite coordinate tests.
The other infinite places enter through \(C\).
