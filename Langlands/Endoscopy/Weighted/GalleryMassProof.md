# Positive mass along a gallery of Iwasawa heights

`galleryMass` proves [GalleryMassStatement](GalleryMass.md). For a gallery
of length $m$, put
$$
 a_i(b)=\|\chi_i(b)-\chi_i(b)^{-1}\|^{d_i},
 \qquad R_i(Hg)=\frac{v_{i+1}(g)}{v_i(g)},
 \qquad r_i(b,Hg)=a_i(b)R_i(Hg).
$$
The proof compares each $r_i$ in its own parabolic coordinates and the
product of all $r_i$ in the reference coordinates.

## A single step

In `exists_ratios`, the common positive multiplier for left translation
by an element of $H$ cancels in each ratio. `QuotientIntegration.descend`
therefore defines $R_i$ on $H\backslash G$. Positivity of the denominator
gives continuity on $G$, and the quotient topology gives continuity of
$R_i$. Thus $r_i(b,\cdot)$ is measurable for each $b$.

`ratio_on_chart` applies to any quotient function given on representatives
by $v_j/v_i$ in a chart adapted to $i$. At a representative
$\iota(m')nk$ the common Levi multiplier cancels, leaving $v_j(n)/v_i(n)$.
The denominator is one on this radical. Taking $j=i+1$ in the chart of
step $i$ gives $r_i(b,H\iota(m')nk)=a_i(b)v_{i+1}(n)$. By `step` this is
the measurable chart function $h_b$ evaluated after the commutator change,
eventually in $b$ and almost everywhere in the original parameters.
This is `ParabolicMotion.represents`.

The [rank one limit](RankOneLimitProof.md) applies to $h_b$ with the
given polynomial formula, pole order and real exponent. The compatible
Levi quotient measure is regular and the radical carries Haar measure.
Local compactness and second countability give the required s-finiteness
on both spaces. The positive finite limit holds almost everywhere for
their product and hence, by `Measure.ae_smul_measure`, also for the
marginal obtained by multiplying by the compact subgroup's volume.
Together with the assumed local finiteness of the fixed orbit, this gives
`ParabolicMotion.factor`. The exponent relation in `step` needs no
additional power calculation here because the chart identity already
includes $a_i(b)$.

## The reference chart

`telescope` expands the same product of all $m+1$ heights in two ways,
separating the first or last factor. At each $g$ this gives
$$
 v_0(g)\prod_{i<m}v_{i+1}(g)
 =\prod_{j=0}^m v_j(g)
 =\Big(\prod_{i<m}v_i(g)\Big)v_m(g).
$$
All heights are positive, so $\prod_{i<m} R_i(Hg)=v_m(g)/v_0(g)$.
Applying `ratio_on_chart` to this product in the reference chart gives
$v_m(n)$. For $m=0$ both products over steps are empty and $v_0(n)=1$.

On the preimage of $K$ in the changed reference coordinates,
`terminal` identifies $v_m(n)$ with the raw norm $W_b(z)$, eventually
in $b$ and almost everywhere in the original parameters. Factoring the
scalars out of the product therefore gives `onRegion` for
$(\prod_{i<m}a_i(b))W_b(z)$. This function is measurable in $z$ for
each $b$. The product clause of [ParabolicMassStatement](ParabolicMass.md)
now applies with the common ambient measures and points, the shared
Jacobian and the measure preserving reference map. It supplies fixed
$0<c\le M$ and $\delta>0$ such that eventually the corrected norm lies
in $[c,M]$ on a subset of $K$ of measure at least $\delta$. The subset
may depend on $b$.
