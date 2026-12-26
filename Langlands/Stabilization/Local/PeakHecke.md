# Separating the outside character after Fourier inversion

The last paragraph of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. II, X.7.2, p. 1230, invokes X.5.4(ii), pp. 1212–1213.
At that point the comparison after summing over the outside characters
has been made at a fixed infinitesimal character. One must vary the
unramified factors to obtain the comparison for each outside character.
`PeakHecke.Statement` isolates this last step and includes its converse.

Work over a number field with an affine group scheme as in `AdelicTwist`,
in the group coordinate of the twisted space. Fix an adelic spectrum `S`,
an ordinary discrete model `P` realizing coefficients `d` with spectral
norms `N`, and an endoscopic family `B` satisfying `B.Inputs N`. These are
the spectral hypotheses of the adelic discrete model and the transferred
discrete decomposition of X.5. Let \(V\) contain the ramified finite places.
The infinite places are always displayed. Let \(f\) be a smooth compact
test finite on both sides at infinity with unit factors off \(V\).

Write \(U\) for the outside level and \(A^V\) for the subgroup trivial at
infinity and on \(V\). In the normalization \(\operatorname{vol}(U)=1\),
`insertAway` is
\[
   h_b(x)=\sum_{q\in A^V/U} b(q)f(\dot q^{-1}x)
\]
for a spherical Hecke element \(b\), a finitely supported left \(U\)-fixed
vector on this coset set. Left invariance of \(f\) under \(U\) makes the
choice of representatives immaterial. The statement asserts that this is
again an adelic test and that its integrated operator on a constituent of
outside character \(c\) equals \(c(b)\) times the integrated operator of \(f\).

There exist matching tests \(g\) for `B` at \(V\). For **each** such choice
and each infinitesimal character \(\nu\), both functions
\[
   c\longmapsto P.\mathrm{value}(K,V,\nu,c,f,0),\qquad
   c\longmapsto B.\mathrm{pairTrace}(g,\nu,c)
\]
have finite support. The first is the ordinary trace at zero shift and the
second the weighted sum on matching tests over transferred labels of X.5.9(1).
They coincide for every \(c\) if and only if the two traces `S.traceAt`
at \(\nu\), for `d` and `B.coefficients`, agree on \(h_b\) for every \(b\).

The equivalence is independent of the local support and cuspidality
conditions of X.7.2. Those conditions enter the earlier comparison that
must furnish the equality on the inserted tests. Equality on the single
unit test alone is insufficient for this deduction.
