# Projective orbit representatives over the ground field

`LatticeStageDescentStatement` concerns a field extension \(K/k\), an
ind-projective presentation \(M\) over \(k\) with a scheme reduction \(X\),
and an action \(b\) of a group scheme \(D\) on \(X\). Suppose there is an
étale surjection \(\pi:X_K\to Y\) to a quasi-compact separated \(K\)-scheme.
The square with sides \(b_K,\operatorname{pr}_{2,K},\pi,\pi\) must be
Cartesian. In particular, the relation is specified on schemes, including
tests with nilpotents.

The conclusion is the existence of a reduced projective closed subscheme
\(j:Z\hookrightarrow X\) over \(k\) for which
\[
  D\times_k Z\longrightarrow X,\qquad (d,z)\longmapsto b(d,j(z))
\]
is finite and surjective. No finiteness of \(k\) or \(K/k\) is required.

This is a derived step motivated by the truncations in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.4, proof of Proposition 3.4.1
(p. 43). The idea is to bound finitely many ground-field affine charts
whose scalar extensions cover the quotient after applying \(\pi\).
`ProjectiveReductionStatement` provides projective closed subschemes
from the reduced stages. The map from a sufficiently large such stage
after scalar extension to \(Y\) is proper and locally quasi-finite. The
Cartesian square relates its pullback to the action map, to which faithfully
flat descent applies. The statement leaves existence and projectivity of a
ground-field quotient open.
