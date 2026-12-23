# Odd-power centralizer frames and regular slices in split types B and C

`Langlands.Endoscopy.SplitBC.SplitPowerSlicesStatement` specializes
`PowerSliceData` to split symplectic and odd special orthogonal groups
for the regular nilpotent comparison of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Let $F$ be a nonarchimedean local field of characteristic zero with a
complete nontrivial ultrametric norm. Take the pinned split group of rank
$n$, its matrix Lie algebra with the entrywise maximum norm, and the
conjugation action. Write $m=2n$ in symplectic type and $m=2n+1$ in odd
orthogonal type. The specified locus consists of $x$ satisfying
$x^l=0\iff m\le l$ for each natural number $l$.

The continuous family of maps and invariants in `PowerSliceData` are
$$
C_x(z)=\sum_{j=0}^{n-1}z_j x^{2j+1},\qquad
\chi_j(x)=\operatorname{tr}(x^{2j+2}).
$$
The maps are injective at points of the specified locus and span the Lie
centralizers throughout a neighborhood of each such point.

For a germ of dimension $2n^2$ with regular orbit terms on this locus,
apply the slice conclusion of `PowerSliceData`. It requires an exponential
chart, Haar measures, a contracting nonzero square ray, a nonempty row
covering one full invariant fiber, distinct orbits in each family, and
frame masses $c_r\ne0$ at the nilpotents and $a_j$ on the row. On every
incidence of a nilpotent $x_r$ with a row orbit $j$ along the ray, the
row weight must be $\Delta_r a_j/c_r$. Under these hypotheses the
invariants are continuous and invariant under the group and the regular
slices hold for $\Delta$.
