# Integrating a facet test along the radical

`Langlands.Endoscopy.Weighted.Facet.radicalIntegral` proves
[`RadicalIntegralStatement`](FacetRadicalIntegral.md). In Waldspurger,
*Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §5.3, p. 1791, the integral just before (9) converts an
inflated test to the inflation of a finite average. The volume computed
here is the radical lattice ratio in $c_2$ with the depth-zero lattice
assigned mass one. The calculation takes the compatible charts, realized
finite grades, cocharacter and common valuation grid as hypotheses.

## Splitting and reduction

Write $L_q$ and $M_q$ for the ambient and smaller lattices at the given
position, $U$ for `C.radicalLie ν`, and $U_q=U\cap L_q$ for the lattice
viewed inside $U$. By [`radicalSupport`](FacetRadicalProof.md), each
$N\in U$ has zero toral component and vanishing root coordinates at all
nonpositive weights. In particular it vanishes on $S$. Outside $S$ the
coordinates of $j_*Y$ vanish by `Chart.Coordinates.Restricts.coords`.
Thus if $j_*Y+N\in L_d$, the bounds outside $S$ are exactly those on $N$,
and the remaining bounds on $N$ hold automatically. Subtraction gives
$j_*Y\in L_d$, hence $Y\in M_d$ by restriction. Addition proves the
converse in `split_mem`.

`extend_grade` lifts each smaller grade element to $M_d$. By compatibility
of leading terms, mapping this lift into $L_d$ realizes its extension by
zero as an ambient leading term. This gives an additive map $I$ on grades
and rules out the fallback case in `Transport.radicalAverage`.

For each depth $q$, `restrict_reduction` uses the image equality in
`radicalSupport` to restrict ambient reduction to a surjection
$p_q:U_q\to B_q$, where $B_q$ is `t.radical w v q`. The inclusion of $U$
is a closed embedding by
[`UnipotentHaar.isClosed_submodule`](UnipotentHaarProof.md). Both $U_q$
and the fibres of $p_q$ are preimages of compact open sets given by
[`latticeTopology`](FacetLatticeTopologyProof.md), so they too are
compact and open.

## Lattice volume

For $q$ on the grid, each root bound $q-v(\alpha)$ is on it too. For a
finite root valuation, multiplying by $e>0$ converts the strict bound
into an inequality of integers. It is equivalent to the weak bound at
$q+1/e$. An infinite valuation satisfies both bounds. The toral part of
$N\in U$ is zero, so `strict_next` needs no grid condition on toral
valuations. By `Chart.Coordinates.reduce_zero_iff` this identifies
$\ker p_q=U_{q+1/e}$.

Put $k=|ed|$ and $q_i=\min(d,0)+i/e$. Since $ed$ is integral, `grid_length`
identifies $k$ with the absolute numerator used by `Transport.radicalRatio`.
The volume calculation of [`radicalGrade`](RadicalGradeProof.md) gives

$$
  \frac{\operatorname{vol}(U_{q_0})}{\operatorname{vol}(U_{q_k})}
  =\prod_{i=0}^{k-1}|B_{q_i}|.
$$

`grid_volume` reindexes this product with `Fin.prod_univ_eq_prod_range`.
For $d\le 0$ the depths run from $d$ to zero, giving the product as
$\operatorname{vol}(U_d)$. For $d>0$ they run from zero to $d$, giving
the reciprocal. Each index multiplies the next lattice volume, which
explains the correction of the sum printed in §4.1, p. 1776. At $d=0$
the empty product is one.

## Integral

On $M_d\times U_d$, additivity and compatibility of leading terms give
ambient reduction $I(\overline Y)+p_d(N)$, viewing $B_d$ in the ambient
grade. The integration part of `radicalGrade` now gives integrability
and the integral as $\operatorname{vol}(U_d)$ times the inflated average.
For $Y\in M_d$ this average is

$$
  |B_d|^{-1}\sum_{b\in B_d}\varphi(I(\overline Y)+b).
$$

For $Y\notin M_d$ the integrand vanishes everywhere by `split_mem`.
`average_eq` identifies the finite average with `Transport.radicalAverage`,
and the volume formula supplies the coefficient of the smaller inflation.

The source is `waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
