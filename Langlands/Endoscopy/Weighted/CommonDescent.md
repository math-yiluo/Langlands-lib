# Both descent sums in the same centre coordinates

`CommonDescentStatement` relates the elliptic parameters of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.3, pp. 161–164, to
the fixed centre calculation on pp. 164–170. It specifies (16) at
the level of subgroups and Euclidean Levi spaces.

Fix an `EllipticDiagram` \(D\) satisfying `Compatible` and
`CenterProduct`. The two maps on `D.Common` keep different information.
At \(x=(s',\bar L)\), the map `eI` projects \(s'\) to the barred lift
for \(\bar L\). The map `eJ` keeps \(s'\) and passes from \(\bar L\)
to \(L_\epsilon\). The determinant in both coefficients is
\(d(x)=D.dI(\bar L)\), since the two decompositions in (14) agree.

For every \(x\), `RealizesCenters` identifies each subgroup used
in the sums with the corresponding subgroup of `FixedCenterDiagram`
\(P_x\). In particular the ordinary barred ambient centre in the
index is the fixed centre defining the quotient of lifts. This
identification and equality of the projection maps make the index
`P.fiberIndex` precisely the fibre size in (13). The epsilon Levi
centre is the value of the supplied family \(Z\) at \(s',L_\epsilon\).
The hypotheses specify the subgroups themselves, without assuming
equalities of weighted summands.

The statement gives nonvanishing of the barred ambient index and
fibre index, agreement of determinants, and the expansions
\[
 I=\sum_x P_x.cI(d(x))\,s_I(e_I(x)),\qquad
 J=\sum_x P_x.cJ(d(x))\,s_J(e_J(x)).
\]
Here \(I,J\) are `barredDescentSum` and `epsilonDescentSum` of §6.2
and \(s_I,s_J\) are arbitrary stable values. This is a conditional
formulation for finite sets of Levis and elliptic lifts. Realization
by reductive groups, comparison of the two coefficients via (20)
and the stable identities on the simply connected covers are separate
mathematical steps.
