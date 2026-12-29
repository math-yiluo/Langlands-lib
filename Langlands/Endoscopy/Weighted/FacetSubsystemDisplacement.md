# Detecting a displacement by the determinant on a unipotent radical

`Facet.SubsystemMotion.displacement_zero` compares two transports of geometric Lie
filtrations. Write $i:M\to G$ for the subgroup embedding, $S\subseteq R$ for its
roots in the common character lattice, $m$ for the rational subgroup element, and
$g$ for the geometric change of chart. Suppose the subgroup transport carries $v$
to $w$, with the character heights prescribed by `Chart.CarriesTo`. The ambient
transport carries $v$ to $w+c$. If $c$ is invariant under the target descent
action and vanishes on $S$, it vanishes on all of $R$. This conclusion concerns
root values only. It allows directions invisible to every root.

The proof uses the positive weight spaces of a rational cocharacter to test the
sign of the unknown displacement. The determinant estimate comes from
`FacetBoundVolume`.

## Comparing the transports in the target chart

Let $K$ be the separable closure of the ground field $F$, let $y$ be the point
of $M(K)$ obtained from $m$, and put $x=g y^{-1}$. In the target chart the
ambient adjoint action of $i(x)$ takes every vector bounded at $w+c$ and depth
$d$ to one bounded at $v$ and the same depth. Indeed, undoing the change of
chart cancels the factor $i(g)$. What remains is the inverse of the given
rational transport. In the ambient filtration equivalence `hb`, Lean uses the
implication from the bound in the target chart to the bound in the source chart.

For each rational character $\chi$ of $M$, the height condition gives

$$
\operatorname{ord}_K\chi(x)=(w-v)(\chi|_T),
$$

where the restriction denotes `LeviHeight.restrict` in the common lattice.
The sign in this equality follows from `inverse_height`. Naturality of the
coefficient unit identifies $\chi(y)$ with the image of $\chi(m)$ in $K$.
The extended valuation agrees with the ground-field order there, and the
valuation height of $m$ is the negative of that order.

## A radical with prescribed signs

`vanish_of_bound` applies `exists_integral_signs` to the real-valued form
obtained from $c$. It gives an integral form $l$ with the same positive and
zero roots, invariant under the same lattice actions. By
`Chart.Realizes.exists_inApartment` it comes from a rational cocharacter
$\nu$ in the target apartment. The vanishing on $S$ implies that $i(M)$
centralizes $\nu$ by `Chart.Restricts.le_centralizer`. Thus conjugation gives
an action of $M$ on the subgroup $U$ represented by the unipotent radical of
$\nu$.

Write $R_+=\{a\in R\mid l(\alpha_a)>0\}$. The image of the geometric Lie
algebra of $U$ has precisely the coordinates indexed by $R_+$. To see this,
`radical_range` takes the chart projection $p$ retaining the toral part and
the nonpositive weights. Over $F$, `dynamicLie` identifies the image of the
differential with the sum of the strictly positive weight spaces. Scalar
extension and `Chart.InApartment.project_weight` show that $p$ annihilates
its image over $K$. Conversely, the rational weight spaces span the geometric
Lie algebra after scalar extension. On each rational weight space $1-p$ is
zero or lands in the indicated image. Hence it has this property everywhere,
so every vector in $\ker p$ lies in the image.

`radical_support` expresses this kernel condition in coordinates. Restriction
to $R_+$ is injective there, and any family of positive coordinates extends by
zero to a vector in the kernel. This gives the basis in `radical_basis`.
`basis_image` identifies its vectors with the ambient chart root vectors under
the differential of the inclusion.

## The determinant comparison

Let $f$ be the differential of conjugation by $x$ on the Lie algebra of $U$.
`differential_inclusion` relates the action to the ambient adjoint action by
computing on dual numbers. For a point of the subgroup chart torus,
`Chart.Restricts.torus_reverse` gives an ambient chart torus point with the
same character values. The chart action formula then multiplies each positive
coordinate by the value of its root. Thus the rational determinant character
of the action on $\operatorname{Lie}(U)$ restricts to
$\sum_{a\in R_+}\alpha_a$. `determinant_weight` proves this by computing a
diagonal determinant and using equality of characters on torus points.

In `sum_nonpos`, test the transported bound on the vector at $a\in R_+$
with depth $(w+c)(\alpha_a)$. For each $b\in R_+$ the resulting matrix entry
satisfies

$$
\operatorname{ord}_K f_{ba}\ \ge\ (w+c)(\alpha_a)-v(\alpha_b).
$$

Applying `det_bound` and evaluating the determinant character at $x$ yields

$$
\sum_{a\in R_+} ((w+c)(\alpha_a)-v(\alpha_a))
\ \le\ \operatorname{ord}_K\det f
\ =\ \sum_{a\in R_+}(w-v)(\alpha_a).
$$

Consequently $\sum_{a\in R_+}c(\alpha_a)\le 0$. All summands are strictly
positive, so $R_+$ must be empty. `vanish_of_signs` now applies the same
nonpositivity of root values to each opposite root, giving the desired
vanishing.
