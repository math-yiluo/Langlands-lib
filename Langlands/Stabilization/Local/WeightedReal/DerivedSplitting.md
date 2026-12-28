# A direct sum over real derived cosets

In *Stabilisation de la formule des traces tordue*, vol. 1 (2016),
V.2.1, pp. 496–497, Mœglin–Waldspurger use (8) in the proof of (6) to
keep the pieces of a geometric distribution inside the same subspace.
`DerivedSplittingStatement` gives this step as an algebraic direct sum
for every subspace closed under the character action.

Let \(d:H\to G\) represent the derived subgroup of a connected reductive
real group and set \(N=d(H(\mathbb R))\). In a rational chart with
geometrically inner twist \(\alpha\), use the invariant orbital quotient
\(A.Q\) of `realArchOrbital`, with the source measures and character of
`SourceData`. Write \(P_S\) for the continuous forms on that quotient
supported on \(S=Nx\). Support means vanishing on tests whose topological
support misses \(S\). Each distinct set \(Nx\) indexes just one summand.

`ClosedUnderAffineCharacters` requires that for each smooth invariant
character \(\chi:G(\mathbb R)\to\mathbb C^\times\), a subspace \(M\)
contains the form
\[
 [f]\longmapsto \delta([\chi f])
\]
for \(\delta\in M\) whenever represented by a continuous form on the
quotient. Invariance here means \(\chi(g^{-1}x\alpha(g))=\chi(x)\).
The character takes value one at the chart origin. Multiplying it by a
nonzero constant does not change the closure condition on a subspace.

The statement assumes the Endoscopy orbital convergence theorem
`Transfer.Archimedean.OrbitalStatement` and the Trace Formula finiteness
theorem `RealAdjointFiberStatement` for every twist and characteristic
polynomial on \(H\). It asserts independence of the \(P_S\) and
\[
 D_{\rm geom}\cap M =
 \bigoplus_{S=Nx} (D_{\rm geom}\cap M\cap P_S).
\]
The independence comes from disjoint closed supports and locality of
distributions. For generation one takes a closed geometric support over
finitely many cosets and recovers each piece by a linear combination of
character multiples. No assertion of stability after central projection
is included.
