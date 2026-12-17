# Recovering a real signed chart with prescribed reflection

`Langlands.Endoscopy.Real.realEllipticAlignment` proves
[`RealEllipticAlignmentStatement`](RealEllipticAlignmentStatement.md).
It inverts the [frame construction](RealEllipticFrameStatement.md) for an
isometry $Q$ satisfying the signed column rule and invariant under simultaneous
exchange of the last two rows and columns. The argument uses neither a choice
of determinant sign nor an ordinary plane, so it also covers $m=0$.

## Solving for the complex coordinates

Write $j^*$ for the opposite axis in the same plane, $C_r$ for `changeBasis m r`
and $A$ for `EllipticDenominator.axes m`, which lists the first and second
entries of the pairs on the left and right axes. Expanding $Qv$ and applying
the column pairing in `EllipticFiltration.Isometry` gives

$$
\sum_j Q_{ji}(Qv)_{j^*}=v_{i^*}.
$$

This is `read_coordinate`. It proves injectivity of $Q$. Expanding the first
factor of $\sum_j (QAu)_j(QAv)_{j^*}$ and using the same identity on the
second gives `cross u v` by `cross_axes`.

Since $r^2=d$, `EllipticFrame.change_pair` identifies the split pairing of
$C_rx,C_ry$ with the ambient form on $x,y$. Thus any vector in the kernel of
$C_r$ lies in the radical, which is zero by `EvenOrthogonal.form_nondegenerate`.
Both $Q$ and $C_r$ are now injective endomorphisms of a finite-dimensional
space. Inverting the first and grouping the coordinates into pairs gives the
complex linear equivalence $F$ determined by

$$
QA F(x)=C_rx.
$$

The two pairing identities show that $F$ carries the ambient form to `cross`.

## Descent to real planes

Let $\rho$ be `realIndex m`. It exchanges the last two axes for even $m$ and
fixes every axis for odd $m$. On pairs write
$D_s(u,v)_i=(s_i\overline{v_i},s_i\overline{u_i})$.
In `columns_descent`, splitting the matrix product into the two sums over
planes and using the signed column rule at $j$ and $\rho(j)$ gives

$$
(QA D_s z)_j=\overline{(QA z)_{\rho(j)}}.
$$

Here $\rho^2=1$ and each $s_i$ is $1$ or $-1$. The conjugation hypothesis on
$r$ gives the corresponding formula for $C_r$ by `EllipticFrame.conjugate`.
Injectivity of $QA$ therefore implies $F(\bar x)=D_s F(x)$.

For a real vector $x$, let $f_i(x)$ be the first entry of $F(x)_i$. The
second is $s_i\overline{f_i(x)}$, so $f$ is injective. The real dimensions
of the source and target are both $2(m+1)$, making $f$ a real linear
equivalence. With $z=f_i(x)\overline{f_i(y)}$, the contribution of plane $i$
to `cross` is $s_i(z+\bar z)=2s_i\operatorname{Re}(z)$. Summing and using
injectivity of the inclusion of the reals into the complex numbers gives the
`signed` isometry. Thus `restrict_chart` packages $f$ as the real chart and
$F$ as the coordinates of its complex chart $E$.

## Checking the frame and mirror

Evaluating $QA F=C_r$ on $F^{-1}A^{-1}$ of each standard basis vector gives
`frame r E = Q` column by column. For the mirror, let $P$ exchange the final
split axes. The ambient reflection $\epsilon$ negates the second binary
coordinate, so it exchanges $x+ry$ and $x-ry$ and $C_r\epsilon=P C_r$.
Reindexing the matrix sum by $P$ and using simultaneous row and column
exchange gives $QA\,\mathrm{lastSwap}=PQA$. Cancelling $QA$ yields
$\mathrm{lastSwap}\,F=F\epsilon$. By `ComplexChart.mirror_apply` this is
exactly the equality of $E.\mathrm{mirror}$ and $\epsilon$ in the full
orthogonal group.
