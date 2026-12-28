# Toral support at discriminant order two

The exceptional unramified pair of Halleck-Dubé, Lemmas 16.20 and 16.21
(pp. 158–160), leads over a splitting field to a toral Lie element with
discriminant of order two. This module gives a local calculation for that
order over an arbitrary nonarchimedean local field $F$.

Write $K$ for the integral points of a reductive model $M$ of $G$, $T$
for a split maximal torus with inclusion $j$, and $z$ for an integral Lie
element whose full centralizer is this torus. Suppose an integral
cocharacter has generic centralizer $T$ and unipotent radical $U$.
`ToralPoleLine` requires a coordinate $x:F\to U(F)$ with
$x(s)^{-1}x(t)=x(t-s)$, nonintegral values at every simple pole, and
$$
\operatorname{Ad}(x(s)^{-1})z=z+s\varpi X
$$
for some integral Lie vector $X$ and the chosen uniformizer $\varpi$.
The existence of such a coordinate is a hypothesis of this calculation.

Let $r_i$ be the `poleLift` of a residue class $i$, its chosen lift divided
by $\varpi$. The conclusion of `ToralPoleLine.mem_iff` is
$$
\{g:\operatorname{Ad}(g^{-1})z\in\mathfrak g(\mathcal O_F)\}
=\bigcup_i T(F)x(r_i)K,
$$
with the torus identified with its image. For a fixed torus point the
residue representatives are distinct modulo $K$ (`separate`), since
$r_i-r_j$ is a simple pole for $i\ne j$. The identity for the displacement
gives integrality at each representative (`support`).

For the exhaustion, Iwasawa writes $g=a u k$ with $a$ in the torus,
$u\in U(F)$ and $k\in K$. The generic Levi Lie algebra contains $z$.
Its adjoint operator for this lift vanishes by `ToralCell.ad_eq_zero`, so
the Levi discriminant is one. The ratio of the normalized discriminant
factors is thus the residue cardinality. `ToralCell.radical_cosets_at`
then shows that the indicated cosets exhaust the allowed $u$. Conversely,
$a$ fixes $z$ and $k$ preserves the lattice.

Finally, `projection` shows that $a x(s)K=b x(t)K$ forces $a^{-1}b\in K$.
The unipotent radical is normalized by the torus, so the Levi projection
of the integral product $x(s)^{-1}a^{-1}b x(t)$ is $a^{-1}b$. Apply
`IntegralModel.mem_integralPoints_of_unipotent_mul` to this factorization.
