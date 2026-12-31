# Compact fibers of the height in a standard integral

For two rational parabolic charts \(L,Q\) with `CommonLevi L Q`, write
\(V=U_Q\) and \(U=U_L\). At any \(k\) in their common compact subgroup,
the function on \((U\cap V)\backslash V\) sending the class of \(v\) to
the twisted \(L\)-Iwasawa height of \(vk\) has compact fibers.
`IntertwiningHeightFiberStatement` uses an arbitrary additive identification
of the realized height group with \(\Lambda\).

This is an internal geometric lemma for comparing standard intertwining
integrals in stages. The height is `StandardChart.qHeight` from
`IntertwiningHeight`. The source of the compactness is decay on the
opposite radical chart, together with the finite character orbit under
the twist as in `IntertwiningCone`. Compact fibers allow integration of
the locally constant section at a single height before grouping the
resulting Laurent coefficients under a height projection.
