# The ambient torus and the discriminant in norm coordinates

For a `NormChart` $N$ over $K$ and $p=i(t)e$ with `RegularModel` $m$, the centralizer of the neutral component of the twisted centralizer is precisely the pinned maximal torus $i(T)$ as a subgroup functor. For $a=d(\operatorname{Int}(p)\circ\alpha)$, `ChartDiscriminantStatement` gives $m(a)=N.\mathrm{twistDet}\,(-1)^n\det(a-1\mid\mathfrak g/di(\mathfrak t))$, where $m(a)$ denotes the determinant of $1-a$ modulo its kernel and $n$ is the dimension of the displayed quotient.

Here $G,H$ are affine group schemes over the field and $G$ is locally of finite type. The chart provides split pinnings, the twisted origin $e$ and its action on the source pinning. The inclusion $i$ intertwines that torus action with the twisted adjoint action at $p$ by `NormChart.torus_square`. Differentiating gives the invariant subspace used to define `chartQuotientDet`, the determinant of $a-1$ on the quotient. `signedChartDet` multiplies this by $(-1)^n$ to use $1-a$. The chart coefficient `twistDet` takes the determinant on the pinned torus Lie algebra modulo the fixed subspace of the pinned action.

The centralizer equality identifies the denominator space in the source quotient of KS §4.5 using the definition of $T_\delta$ in §3.3. The determinant comparison specializes [the linear factorization](TorusDeterminant.md) to this setting. This statement concerns the source over the chart field. It imposes no descent or target matching hypothesis.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the determinant on its Lie quotient.
