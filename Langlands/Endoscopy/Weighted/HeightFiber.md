# Centralizer roots in the modified orbital integral

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196, the vectors on the twisted center are
obtained by adding projections from the ordinary centralizer. The
following calculation explains how to use such an identity in a chart
whose faces still carry the individual ordinary roots.

Write $b=A_L$ for the starting center and $P_b$ for orthogonal
projection. For a `RootList` with twisted roots $\beta_i$, directions
$x_i=P_b\beta_i$ and characters $\chi_i$, `RootList.FiberRoots` gives a
map $p$ from ordinary indices to twisted indices, roots $\alpha_j$ in the
ordinary root set, nonnegative slopes $s_j$ and coefficients $d_j$.
It requires

$$
 P_b\alpha_j=s_j x_{p(j)},\qquad
 c_i x_i=\sum_{p(j)=i} d_j P_b\alpha_j\quad(x_i\ne0).
$$

No surjectivity is required. `coefficient` cancels a nonzero $x_i$ to
obtain $c_i=\sum_{p(j)=i}s_jd_j$. In particular an empty fiber there
forces $c_i=0$.

`modified_eq` compares the chamber heights themselves. In the symmetric
correction the sign of the projected root is fixed by membership of
$\beta_i$ in the chamber. On the expanded list use the same twisted
root $\beta_{p(j)}$ and character $\chi_{p(j)}$ for every member of a
fiber. Both the sign and the logarithm are constant there. The proof
regroups the finite sum and applies `coefficient` after distributing the
logarithm and the factor $1/2$. If $x_i=0$, both signs project to zero,
so both contributions vanish for any coefficients.

`HeightOrbit.fiber` applies this identity in `RelativeFiberStatement`,
which is an explicit hypothesis. It uses the initial positive heights,
the unit test and the unramified character of the orbit. Separation
implies density of the allowed central shifts. The remaining geometric
inputs include a closed equivariant embedding, compatible relative
heights, a unitary character, root alignment, face sections and
`RelativeRaoFace` for each selected piece with the individual ordinary
parameters. At every outer representative the translated integrand then
agrees near one in general position with a finite linear combination of
parabolic terms on the given inner quotient. The measure and the
moving discriminant are unchanged. The calculation supplies no outer
support estimate and makes no assertion of uniformity in the
representative.
