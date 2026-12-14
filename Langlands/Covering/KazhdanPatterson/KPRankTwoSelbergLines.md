# Spherical insertions on the inducing lines

`RankTwoMoments.LineMoments` is a scalar version of the discrepancy in
Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, §4.1 (2)
on p. 166 and §4.2, pp. 167–168, especially (3) after Lemma 2 (source
`flicker-1980-covering-groups-gl2`, SHA-256
`ae4892286494572ea18a512b802c66f7d83af68c1e3dd603d7283e6e63a35d3b`).
It models the continuous part before the vanishing argument. The use of
[words](KPRankTwoSatakeMoments.md), an explicit summability requirement
on the line densities and the freedom to vary the central parameter among
lines are internal to this formulation.

## Assumptions

Let $z_i$ and $y$ be systems of pairs of nonzero complex parameters over a
set of places $W$. Write $u$ for the sum and $d$ for the product of a pair.
Take summable coefficients $c_i$ and a scalar $b$. For each word $P$ in
$u_w,d_w,d_w^{-1}$ the required identity is

$$
 \sum_i P(z_i)c_i-P(y)b = \sum_l \int_{\mathbb R}P(v_l(s))\,a_l(s)\,ds.
$$

The densities $a_l$ are integrable with summable $L^1$ norms. At each
place on each line, `UnitaryLine` requires parameters of the form
$\delta\exp(\pm i(\omega s+\theta))$ with $|\delta|=1$ and $\omega\ne0$.
All the data are fixed as $P$ varies. To apply `LineMoments.insertions`,
also suppose $z_{iw}$ satisfies `Hermitian` and $|u(z_{iw})|\le R_w$
uniformly in $i$ at each $w$.

## Extension to spherical tests

For each choice of local $p$-adic fields, any finite tensor of spherical
tests and any place $w_0$, the theorem gives `KPIntertwiningLines` for the
remaining difference as a function of one more arbitrary test at $w_0$.
It also proves summability of the discrete terms both before and after the
extra insertion. The marked tests are $U=q^{-1/2}T_1$ and $D=T_2$.

The proof uses $u(v_l(s))=2\delta\cos(\omega s+\theta)$ and
$d(v_l(s))=\delta^2$ at each place. These imply `Hermitian` and $|u|\le2$,
so the marked tests act by the indicated cosine and constant, and their
adjoints have conjugate values. The triangle inequality gives the common
squared distance bound `radius` from the values for $y_w$ on both the
lines and the discrete family,

$$
 (|R_w|+2+|u(y_w)|)^2+(1+|d(y_w)|)^2.
$$

Each word is bounded on the discrete family since $|d|=1$ even for the
negative powers. The same calculation with bound $2$ for the sum gives a
uniform bound on the lines, where the word is also continuous in $s$.
Thus the weighted discrete series is summable. The norm of the weighted
density is bounded by a constant times $|a_l(s)|$, which gives both
integrability and summability of the integrals of the norms. This justifies
the use of the scalar identity as a convergent sum of integrals.

These properties and the identity pass through addition and scalar
multiplication by linearity of the integral and of convergent sums.
`spherical_tests` therefore gives them for a tensor of arbitrary spherical
tests. Absorb its values into the coefficients and densities. Then
`spherical_tests_mul` gives the identity with these same weights for every
extra test, including when $w_0$ was used in the tensor. The theorem leaves
the automorphic realization and scalar moment identities as hypotheses.
