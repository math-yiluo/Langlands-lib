# Compact tests on the full family of discrete labels

For Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1230, the ambient term uses the normalized discrete
traces of X.5.1, p. 1206, over all infinitesimal and spherical labels.
`CompactSpectrum.Statement` gives a compact-test estimate for that term.
The counting input plays the role of the discrete multiplicity estimates
in X.7.3, pp. 1231–1232.

Let \(P\) be the adelic discrete model. Assume `CountedDiscreteSpectrum`
for the untwisted right action on the canonical quotient and for the
untwisted induced source action of each proper Levi. This includes
spectral counting data for the discrete part at each compact open finite
level, with a common system of differential operators for each action.

Fix a level system \(K\), a finite set \(V\) and a compact adelic test
\(f\). Write \(t_j(p)\) for `P.value` at frequency \(p\) with
\(j=(\nu,c^V)\). Each function \(t_j\) is continuous and integrable.
There are two bounds on the full family.

\[
 \sum_j\int |t_j(p)|\,dp<\infty,\qquad
 |t_j(p)|\le w_j\quad\text{for all }j,p,\quad \sum_j w_j<\infty.
\]

The `atHeight` coefficients are absolutely summable at every height.
The estimates apply to the model's actual sum of main and weighted
proper terms, with the standard intertwining operators chosen at each
label. This concerns compact tests. The almost compact Levi test of the
proposition in X.7.3 requires further estimates.
