# Local support in the reflection comparison

This is a criterion for comparing the evaluation cups used in the
study of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue* I, I.6.3(13). It permits nontrivial cochain values at a
reflection when the relevant geometric arguments annihilate the
corresponding periods.

Use the notation of `TorusLogCup`, writing the cycles as \((x,v)\)
and \((z,r)\). Fix a reflection \(s\). A `LogSupport` is a subcomplex
of logarithms stable under the centralizer of \(s\). Say that a
geometric argument kills a support if it evaluates to one on every
element of the exponential kernel in the corresponding degree of
that support. Equivariance preserves this condition under the centralizer.

`LocalSupport` uses two such subcomplexes \(D,F\) with \(D^0\subseteq F^0\)
and \((s-1)F\subseteq D\). Assume \(z_s\) lifts into \(D^0\), all
\(z_g\) for \(gs=sg\) lift into \(F^0\), and \(r\) lifts into \(F^1\).
Require \(x_s\) to kill \(F^1\), each such \(x_g\) to kill \(D^1\),
and \(v\) to kill \(D^0\).

Choose logarithms in these subgroups with \(L_1=0\). Then \(b_s\)
belongs to \(D^1\), each \(b_g\) to \(F^1\), and \(c_{s,s}\) to \(D^0\).
For a commuting \(g\) the difference
\[
 c_{g,s}-c_{s,g}=(g-1)L_s-(s-1)L_g
\]
also belongs to \(D^0\). Thus the lift with scalar one squares to the
identity and commutes with the preimage of the centralizer. The change
of logarithms transports this lift to the original cup.

`comparison_of_local` permits a separate choice of both representatives
at each simple reflection. The local test can be the support condition,
the geometric or dual reflection norm, or two point norms. A lifted
dual boundary preserves the cup and a geometric boundary contributes
a coboundary. The resulting local lifts give a splitting by
`WeylReflectionLift`, hence equality of the two restricted pairings
under the twist and action hypotheses of `WeylRestriction`.
