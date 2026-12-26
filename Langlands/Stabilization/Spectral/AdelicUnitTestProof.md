# Proof of exhaustion and simultaneous detection

`adelicUnitTest` proves `AdelicUnitTestStatement`. It supplies the enlargement
of the set of places used for a finite-dimensional span of characters in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.4, printed pp. 1212–1213. The omitted factors are the unscaled indicators
in the group coordinate, as in `AdelicUnitTest`.

## Support and right invariance

Write \(\Omega_V\) for the subgroup of elements whose components outside
\(V\) lie in the prescribed open subgroups. These sets are open by
`isOpen_offSubgroup`. They cover the adelic group because each point lies
in the prescribed levels at almost all finite places. A finite subcover of
the compact support, followed by a union of its index sets, puts the entire
support inside \(\Omega_V\) for every sufficiently large \(V\).

Write \(C_V\) for `CanonicalSelectedTrace.outside L V`. For any open
neighborhood \(U\) of the identity, the compact set \(C_\varnothing\setminus U\)
is covered by the open sets where some finite component differs from one.
Indeed every point of this compact set has trivial infinite component and
is different from the identity. The finite places in a finite subcover
suffice to ensure \(C_V\subseteq U\) for every larger \(V\).

Use as \(U\) the preimage under finite projection of an open subgroup
fixing the test on the right. Since members of \(C_V\) have trivial
infinite component, right translation by them fixes the test. Two members
of \(\Omega_V\) with the same displayed coordinates differ by right
multiplication by a member of \(C_V\). Choose one representative in each
nonempty fiber of the displayed coordinates on \(\Omega_V\) and use the
test value there. Give empty fibers value zero. Together with the support
bound this gives the indicator formula of `IsUnitOff`.

## Detection

Let \(Z_V\) be the subspace of \(E\) vanishing on every test that has the
specified form at **all** sets of places containing \(V\). This last condition
makes \(Z_V\) decreasing in \(V\) directly. Choose a finite set giving the
smallest dimension. Inclusion and equality of finite dimensions give equality
of the subspaces at all larger sets. Their common value is zero because every
test has the specified form eventually. The kernel of restriction to the
tests at \(V\) alone is contained in \(Z_V\), as required.
