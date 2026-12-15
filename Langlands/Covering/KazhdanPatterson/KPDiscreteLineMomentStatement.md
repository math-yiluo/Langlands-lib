# Mixed words and discrete Hecke moments

`KPDiscreteLineMomentStatement` isolates the continuous part of the outside moment problem by combining `RankTwoMoments.LineTrace` with `KPDiscreteHeckeMoment`. It is an internal implication for arbitrary signed coefficients.

Take a nonempty set $W$ of outside places, pairs $z_{kw}$ of nonzero complex numbers for $k\in I\sqcup J$, and reference pairs $y_w$. Write $T$ for the sum of a pair and $D$ for its product. All pairs are Hermitian in the sense $|D|=1$ and $D\overline{T}=T$. Assume a bound on $|T(z_{kw})|$ uniform in $k$ at each $w$. The indices in $I$ agree with $y$ in both $T$ and $D$ everywhere, and each index in $J$ differs somewhere.

Give $I,J$ coefficients $a,b$ respectively and call the combined coefficients $c$. Assume that for every finite list of letters $(w,m,n)\in W\times\mathbb N\times\mathbb Z$ the sum

$$
 \sum_k c_k \prod_{(w,m,n)\text{ in the list}} T(z_{kw})^m D(z_{kw})^n
$$

converges unconditionally to the value on that list of a single `LineTrace`. The latter sums integrals of the words against integrable densities on unitary lines, with summable absolute integrals. Then `KPDiscreteHeckeMoment W a` holds. Thus this hypothesis on the comparison allows for continuous lines even when the desired discrete identity has zero right-hand side. No global trace expansion is asserted here.
