# A dyadic congruence subgroup of the hyperbolic unitary plane

`Langlands.Hecke.UnitaryCongruence.Plane` records matrix coordinates for a group over a nontrivially normed field $E$, with an isometric field automorphism $\sigma$ and a skew element $i$ of norm one. The inverse of a matrix $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ has rows $(\sigma d,\sigma b)$ and $(\sigma c,\sigma a)$. The construction assumes $0<r=|2|<1$, the congruence $|x\sigma x-1|\le r$ for units, and $|x|^2\le r$ for skew elements of norm less than one. Here skew means $\sigma x=-x$. The subgroup arguments use the ultrametric inequality.

The definitions implement the first level of the example in `notes/renard/v53-subalgebra-finiteness-counterexample.md`. On the skew line, multiplying the two cosets of $2\mathcal O_F$ represented by $0,1$ by $2i$ gives the two congruence classes represented by $0,2i$ modulo $4$ on that line. Extending the balls to the whole matrix field gives a condition that can also be imposed on matrix entries off the skew line.

* `Plane.integral` requires all four entries to have norm at most one.
* `Plane.Root` is the union of the closed balls of radius $r^2$ at $0$ and $2i$.
* `Plane.level` imposes `Plane.Level`. The diagonal entries are within $r$ of one and within $r^2$ of one another. Both off-diagonal entries satisfy `Root`.

The two balls form an additive subgroup since $2(2i)$ belongs to the first ball. Scaling by an element within $r$ of one preserves this condition since every element in either ball has norm at most $r$. The same estimates and the inverse formula give closure of the level under products and inverses. `level_le_integral` follows since both diagonal entries have norm one.

`Plane.conj_mem` proves stability under conjugation by integral matrices. In each row at least one entry is a unit by the diagonal equations of the product with the inverse. Orthogonality makes the quotient of the other entry by this unit skew. Thus each row entry $x$ has $x\sigma x$ within $r$ of zero or one. Each conjugated off-diagonal entry is a sum of the two original off-diagonal entries weighted by such coefficients, up to an error of norm at most $r^2$. Modulo that error the two new diagonal entries have the form $D+s,D-s$, where $D$ is the old lower diagonal entry and $|s|\le r$. This uses the off-diagonal equations of the inverse times the matrix. Their difference is therefore bounded by $r^2$.
