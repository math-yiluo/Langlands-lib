# Comparing the connected elliptic sum at one radius

Arthur, *The Endoscopic Classification of Representations*, §3.2, (3.2.3), pp. 134–135, writes the ordinary discrete distribution as a sum of transfers of stable forms indexed by elliptic classes. The comparison here uses the connected component formula `HeckeDiagram.Principal.Identity` and the two adelic formulas in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1 (1)–(2), p. 1241. The source recursion is the stable subtraction in X.5.8, pp. 1216–1217.

## Data on one test

`Display` compares a compact adelic test $\varphi$ to an ordinary test on a component. It supplies an outside-unit level $V$, matching representatives for its active endoscopic data, an ordinary level $W$ with its matching representatives, and a bijection of the two finite sets of active classes. The `HeckeComponent.Dictionary` at $t$ specifies the trivial twist and character, the central lift and the coefficient and character identifications on the support of the ordinary invariant trace. Unmatched constituents of that radius must be invisible. The levels can differ.

`SourceAligned` reads a self class on the same site and a proper class on the corresponding child. In each case `HeckeDiagram.Aligned` identifies the source test and stable coefficients with the output data of recursive ordinary subtraction. This includes the comparison data at the lower steps. It permits the application of `heckeOrdinarySum` to obtain the equality of the stable values. The top-level bijection has no weight or size compatibility built into it.

## Difference of the formulas

Write $a_j$ for the stable source trace at its own radius $t$ and $b_j$ for the sum over labels whose images have target radius $t$. Let $u_j$ be the ordinary weight at the corresponding active class and $w_j$ the MW weight. Under `D.Inputs`, `B.Inputs N`, nonnegativity of $t$ and the connected identity at $t$, `Display.compare` proves

$$
 \operatorname{tr}_t(d,\varphi)-\operatorname{tr}_t(B.\mathrm{coefficients},\varphi)
 =\sum_{j\in B.E(V)}\big((u_j-w_j)a_j+w_j(a_j-b_j)\big).
$$

Indeed `heckeDictionary` gives the invariant side. The finite clause of the connected identity, reindexed by the bijection and evaluated by `heckeOrdinarySum`, gives the sum of $u_j a_j$. `FixedRadius.formula` supplies the sum of $w_j b_j$. Subtracting term by term gives the displayed expression.

`Display.agree` sets this difference to zero under equality of the active weights and `PreservesSize` on occurring source labels. For a quasisplit site `of_quasisplit` applies `heckeConnected` with the nonquasisplit comparison discharged by contradiction. With one such compatible display per adelic test, `identity_iff` then yields the radius identity for **all** matching representatives. The reduction is conditional on the diagram inputs, recursive displays and transfer data. It does not construct these identifications, prove the global weight normalization, or identify a nonexhaustive family with the full elliptic family.
