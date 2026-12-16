# Projecting a coheight bound from a fibre

`Langlands.AlgebraicGeometry.incidenceProjection` proves
`IncidenceProjectionStatement`. This is the pointwise projection argument
inspired by Ngô, *Le lemme fondamental pour les algèbres de Lie*, proof of
Proposition 5.7.2, pp. 103–104 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
There the incidence bound is $\sum_i(\delta_i+1)$ in a product with
$n$ curve factors, and the projected bound is $\sum_i\delta_i$. The
Lean theorem assumes flatness of the evaluation map and treats an
arbitrary smooth projection of relative dimension $n$.

For $x\in T$ write $z$ for the image of $g(x)$ under the inclusion
$Z_c\to Z$ of the fibre of $q$ at $c$. The pointwise part of
`flatCodimension` for the flat map $e:T\to J$ and `integralCoheight` for
the integral map $g:T\to Z_c$ give the first two comparisons in

$$
\operatorname{coht}(e(x))\leq\operatorname{coht}(x)
\leq\operatorname{coht}(g(x))\leq\operatorname{coht}(z).
$$

The fibre inclusion preserves and reflects specialization because it is
a topological embedding. Thus it preserves strict steps in the order on
scheme points, and `Order.coheight_le_coheight_apply_of_strictMono` gives
the last comparison.

Smoothness makes $p$ locally of finite type. Over the locally noetherian
base $A$, `Scheme.Hom.coheight_le_coheight_add_topologicalKrullDim`
bounds the coheight of $z$ by that of $p(z)$ plus the dimension of the
fibre through $z$. By `Scheme.Hom.topologicalKrullDim_preimage_singleton_le_of_smooth`
this dimension is at most $n$. Both lemmas come from
`WeilConjectures.AlgebraicGeometry.FiberDimension`. The proof compares
these bounds in `WithBot ℕ∞` and reflects the inequality back to `ℕ∞`.
Finally, if $d+n\leq\operatorname{coht}(e(x))$, transitivity gives
$d+n\leq\operatorname{coht}(p(z))+n$. Since $n$ is finite,
`ENat.add_le_add_iff_right` cancels it even if a coheight is infinite.
