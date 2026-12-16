# Compact subgroups, triangular factors and support escape

`Langlands.Hecke.UnitaryCongruence.Plane.Realized` describes matrix coordinates on a topological group $H$ with subgroups $D,U,L$. The coordinates embed $H$ with image the matrices whose product with their antidiagonal conjugate adjoint is one. The subgroups are cut out respectively by diagonal, upper unipotent and lower unipotent shape. This specializes the matrix description of `Langlands.GroupScheme.QuasiSplitUnitary` to the congruences of `UnitaryCongruence`. The following calculations derive the geometric and support properties used in `notes/renard/v53-subalgebra-finiteness-counterexample.md` from these hypotheses.

## Topology and triangular factors

The adjoint is continuous by the isometry assumption. Hence the image of $H$ is closed and in a proper matrix field the integral subgroup is compact by entrywise bounds. All the balls defining the level subgroup $K$ are open since their radii are positive. `Realized.openLevel` packages $K$ as an open subgroup. In a topological group it is closed, hence also compact under the same properness hypothesis.

`Realized.iwahori` proves bijectivity of the ordered product of $K\cap L$, $K\cap D$, $K\cap U$. For entries $a,b,c,d$ in row order, $a$ has norm one. The ratios $c/a$ and $b/a$ are skew by the column and row equations and satisfy the level condition. Removing the corresponding lower factor on the left and upper factor on the right leaves a diagonal element of $K$. These same ratios recover the two unipotent factors of any such product, so cancellation recovers the diagonal factor.

`Realized.weak` treats split diagonals with first entry $t$ fixed by $\sigma$ and $|t|\le 1$. Conjugation on the upper group and inverse conjugation on the lower group both multiply the root parameter by $t^2$. If $|t|=1$, the unit bound gives $|t^2-1|\le |2|$. Otherwise the skew bound on $ti$ gives $|t^2|\le |2|$. Both preserve the two allowed cosets.

## Identifying a maximal compact subgroup

Write $u$ for the upper unipotent with parameter $i$. For lower unipotents $v,w$ such that $m=vuw$ conjugates $u$ into $L$ by $m^{-1}u m$, the upper right entry in $u m=m(m^{-1}u m)$ shows that the parameter $x$ of $v$ satisfies $xi=-1$. Thus $|x|=1$ (`Realized.opposite_unit`).

In `Realized.eq_integral`, a maximal compact containing $u,v$ contains their conjugates by any of its elements $g$. The off-diagonal norms in $gvg^{-1}$ are $|b|^2,|d|^2$ and those in $gug^{-1}$ are $|a|^2,|c|^2$, where $a,b,c,d$ are the entries of $g$. The maximum of each off-diagonal norm is attained and dominates its square, so is at most one. These formulas then bound the diagonal entries as well. Maximality and compactness of the integral subgroup give equality.

## Escaping compact support bounds

Let $C$ consist of matrices whose upper right entry vanishes and whose first diagonal entry has norm at most one. It suffices that these two conditions hold throughout $C$. Suppose $S$ contains $p=\operatorname{diag}(w,\sigma(w)^{-1})$ with $r=|2|<|w\sigma(w)|<1$ and all $q_j=\operatorname{diag}(\pi^j,\pi^{-j})$ for a fixed $0<|\pi|<1$. In `Realized.escape` take $n$ upper unipotent with parameter $2i$. For any $k\in K$ with first row $(a,b)$, the upper right entry of $k p n q_j$, multiplied by $\sigma(w)\pi^j$, is

$$a(2i)w\sigma(w)+b.$$

The first summand has norm strictly between $r^2$ and $r$. The other summand has norm at most $r^2$ or exactly $r$. The sum therefore has norm at least $r|w\sigma(w)|$ uniformly in $k$. For a compact set $T$, the upper right entry on $C T$ is bounded by the corresponding bound on $T$. Multiplication by $\sigma(w)\pi^j$ drives that bound to zero. Thus some $p n q_j$ lies outside $K C T$, as required by `HeckeAlgebra.Corner.FiniteGenerationObstructionStatement`.
