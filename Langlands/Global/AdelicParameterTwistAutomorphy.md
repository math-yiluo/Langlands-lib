# Automorphy of twists on a standard parabolic quotient

`Langlands.Global.parameterTwistAutomorphy` proves
`Langlands.Global.ParameterTwistAutomorphyStatement.{u}` for arbitrary `u`. Under the
statement's hypotheses on the standard parabolic family, the maximal compact subgroup
and the closed matrix embedding, every automorphic form \(\varphi\) on
\(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\) remains automorphic after multiplication
by the Iwasawa height power \(m_{P_I}^\lambda\), for every
\(\lambda\in X^*(P_I)\otimes_{\mathbb Z}\mathbb C\).
[Exact statement](AdelicParameterTwistAutomorphyStatement.md)

## Proof

Lean applies `parameterTwistAutomorphyReduction` to `parameterTwistCenterFinite` at
the same universe. The reduction uses left invariance of the height under \(U_I(\mathbb A)\)
and \(M_I(F)\), smooth height pairings and a common open finite level for smoothness,
and right \(K\)-invariance of the height factor to transport the finite-dimensional span
of the right \(K_\infty\)-translates. The polynomial bound on the height factor preserves
moderate growth. [Automorphy reduction](AdelicParameterTwistAutomorphyReduction.md)

For the center condition, the reduction restricts left invariance of the input form to
\(U_I(\mathbb A)\) and applies `parameterTwistCenterFinite`. That theorem transfers an
annihilator to the Levi center, shifts the action by the height character, and pulls
back an ideal of finite codimension in the ambient center that annihilates all twisted
archimedean slices. [Center-finiteness proof](AdelicParameterTwistCenterFinite.md)

## Sources

The assertion is the automorphy of \(\varphi_\lambda\) in Bernstein–Lapid,
*On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37 (2024),
§2.2, p. 191, immediately before (2.1). [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)

The automorphy conditions and the finite transfer between centers used for the
center-finiteness argument come from Mœglin–Waldspurger, *Spectral Decomposition and
Eisenstein Series* (1995), I.2.17, pp. 37–38.
[Mœglin–Waldspurger](https://doi.org/10.1017/CBO9780511470905.004)
