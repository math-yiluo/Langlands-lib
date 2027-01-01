# Smooth projections on flag components

Write $H=G^\circ$ and $C$ for the zero Levi of an inducing pair. For a fixed
$k\in G$ and a left coset $i\in G/(HC)$, `weight k i` is the indicator of
the set of $g$ for which $k^{-1}g$ represents $i$. `projection` multiplies
a smooth induced function by this weight.

Since $H$ is open, the coset space is discrete. The indicator is therefore
continuous. It is invariant under right translation by $HC$ and under left
translation by $H$, the latter by normality of $H$. Right translation by
the split group and the nilradical preserves it because these groups are
contained in $H$. This proves covariance of the product. Each right flow
also preserves the indicator. Multiplying all members of a smoothness
witness by the indicator gives a witness for the product, and induction on
words shows that every right derivative word of the product is the same
indicator times the corresponding derivative of the original function.
For unitary inducing data, the joint continuity criterion
`continuous_smoothInduction_iff_joint` now gives continuity of the projection.
Pointwise summation over the cosets recovers the original section.

## Splitting an intertwiner

Take a generic position $k$ for the minimal pair $B$ with $P^{\mathrm{op}}$
a standard face, and induce from $B^{\mathrm{op}}$. For each flag class $i$
choose a compact chamber representative $z_i$ and take the full generic cell
at $k z_i$. The Whittaker subgroup $U$ lies in $H$ since it is conjugate to
the minimal radical. Thus the projections commute with translation by $U$.

`exists_pieces` assumes a family of intertwiners for which
each map $T_x$ is continuous and intertwines $G$. It assumes two further
properties across parameters. Equality of input values propagates under
right translation by the inducing subgroup of the inner pair, and equality
of input restrictions to $gM$ implies equality of output values at $g$,
where $M$ is the zero Levi of $P$.

Compose $T_x$ with each projection on the source. The resulting maps sum to
$T_x$, are continuous, and intertwine $U$. Suppose two input sections agree
on $Ukz_i$. For $n\in U$ compare the projected values at $n^{-1}km$ for
$m\in M$. If $m$ lies outside class $i$, both projected values vanish.
Inside class $i$, the comparison follows from `agree_on_class`, using the
common covariance under $C$ and the assumed inner propagation. Applying the
restriction property of $T_x$ proves equality of the corresponding outputs
at $n^{-1}k$. Restricting $n$ to the prescribed target cell and enumerating
the finitely many classes gives the asserted slice conditions.
