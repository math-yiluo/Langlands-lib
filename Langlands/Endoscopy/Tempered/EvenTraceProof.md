# Triangular reduction for even special orthogonal groups

`Langlands.Endoscopy.EvenOrthogonal.evenTrace` proves
`Langlands.Endoscopy.EvenOrthogonal.EvenTraceStatement`: over a field of
characteristic zero and for every unit $d$, the trace form
$\beta(X,Y)=\operatorname{tr}(XY)$ on the Lie algebra of the form
$H^m\perp\langle 2,-2d\rangle$ of Appendix A.3 satisfies
`TraceCartan.Realizes` for `CartanLines.evenSO m d`. This is the even
orthogonal calculation of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5,
pp. 190–192, where the torus pairing is
$2(X_1Y_1+\dots+X_{n-1}Y_{n-1})+\operatorname{tr}_{K/F}(X_nY_n)$ with
$X_n,Y_n$ in the trace-zero line $K^0$ of $K=F(\sqrt d)$. The proof does not
use whether $d$ is a square: for a square $d$ the algebra
$F[t]/(t^2-d)$ is split and the same formulas hold.

## Symmetry and nondegeneracy

The Gram matrix is monomial. Let $p$ (`opp`) exchange the two basis vectors
of each hyperbolic plane and fix the two vectors of the binary plane. The
nonzero coefficient in row $i$ is $w_i$ (`wt`) in column $p(i)$, with weights
$1$ on the hyperbolic planes and $2,-2d$ on the binary plane (`gram_row`,
`gram_col`). Evaluating the Lie equation at $(j,p(i))$ shows that
$X$ lies in `lieSpace` exactly when
\[
  w_i X_{ij} + w_j X_{p(j),p(i)}=0 \quad\text{for all } i,j
\]
(`mem`). The test matrix $w_i E_{ji}-w_j E_{p(i),p(j)}$ satisfies this
equation, using $p^2=1$ and $w_{p(i)}=w_i$ (`test_mem`). Pairing it with $X$
gives $w_i X_{ij}-w_j X_{p(j),p(i)}=2w_i X_{ij}$. The weights are nonzero in
characteristic zero, so these tests give left nondegeneracy (`sep`). The
identity $\operatorname{tr}(XY)=\operatorname{tr}(YX)$ gives symmetry.

## Triangular decomposition

Give the two rows of the $i$-th hyperbolic plane the integer levels $i+1$ and
$-(i+1)$, with $i$ starting at zero, and both rows of the binary plane level
zero (`level`). Since $p$ negates levels, projecting onto the entries with
strictly increasing or strictly decreasing level preserves the Lie equation
(`project`); let $U$ and $W$ be these two parts (`strict`). On equal levels
the Lie equation allows opposite diagonal entries $x_i,-x_i$ on each
hyperbolic plane and, on the binary plane, the block
\[
   \begin{pmatrix}0&db\\b&0\end{pmatrix}
\]
(`tor`, `read_tor`). The lower left entry $b$ is the coordinate of the
element $bt$ of the trace-zero line of $F[t]/(t^2-d)$; by
`TraceCartan.trace_apply` an element has trace zero exactly when its constant
coordinate vanishes (`re_zero`). Adding the equal-level part and the two
strict parts is a linear map (`assemble`), injective because the three parts
have disjoint supports and surjective by reading the equal-level entries
(`read`) and the two projections; `coords` is the resulting linear
equivalence.

## The trace pairings

A term $X_{ij}Y_{ji}$ of $\operatorname{tr}(XY)$ with $X$ in $U$ needs the
level of $i$ below that of $j$, so $Y_{ji}=0$ when $Y$ is in $U$ or has equal
levels; the same holds for $W$ with the levels reversed (`upper_pair`,
`lower_pair`). On the equal-level part each hyperbolic plane contributes
$2x_iy_i$, and two binary blocks with lower left entries $b,c$ contribute
$2dbc$, the trace of $(bt)(ct)=bcd$ in $F[t]/(t^2-d)$ (`tor_trace`). This is
`TraceCartan.pairing d` with $m$ plain coordinates and one trace-zero
coordinate, so `TraceCartan.Realizes.blocks` applies.
