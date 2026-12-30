# Simultaneous trace transport to an auxiliary factor

`RegularCellAwayTraceStatement` is an internal fixed-vector formulation for the
comparison of the two actions in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), §5,
pp. 661–663. It uses the ordinary finite adelic action and the operators in
`HarrisCohomologicalTransferHeckeOperators` and
`HarrisTaylorCMKottwitzHeckeTraceReduction`. The formulation comes from the
product decomposition of double cosets in `ProductLevelHecke`.

Let the finite adelic group split as \(G\times H\), with the local group at
\(p\) mapping into the second factor. Fix a compact open \(R\subset H\),
\(y\in H\), a smooth admissible complex representation \(X\) with commuting
\(\Gamma\)-action, \(\gamma\in\Gamma\), \(n\in\mathbb N\), a subgroup
\(L_p\) and a rational Hecke test \(f\) at \(L_p\). There is a smooth
admissible complex representation \(V\) of \(G\) and a \(G\)-equivariant
endomorphism \(u\) such that
\[
 n\operatorname{tr}(D_U(g)\gamma)-\operatorname{tr}(D_U(g)f)
 = \operatorname{tr}(D_J(x)u_J)
\]
whenever \(g\) maps to \((x,y)\) and the compact open \(U\) maps to
\(J\times R\) and splits at \(p\) with local factor \(L_p\). The left
traces are on \(X^U\), with `splitLocalHeckeAction` for \(f\). The right
trace is on \(V^J\) and \(u_J\) is restriction. All groups and carriers
are in universe zero. In particular \(u\) can depend on the test and
\(\gamma\), but the same \(u\) works for every such \(J\) and \(U\).

Each \(D\) denotes the unscaled double-coset operator, a sum over left
cosets of the source level in the double coset as in `LevelHecke.heckeOperator`. For
\(x\in J\) this gives the identity on \(V^J\). The input is in ordinary
coordinates after the inverse-opposite transport of frames. With geometric
Frobenius at \(v_\theta\) one takes the test at \(\theta\circ\mathrm{conj}\).
Thus at fixed split factors \((w,\bar w)\) and rank-three multiplicities
\((2,1)\), the determinant valuations of the transported test at the first
power stay \((1,2)\), as in the [frame conventions](../../../../../notes/harris/cm-frame-frobenius-conventions.md).
This statement neither changes the test nor asserts a Frobenius identity.
