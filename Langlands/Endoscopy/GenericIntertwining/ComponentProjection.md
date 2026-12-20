# One constituent and its two inducing functionals

AGIKMS (arXiv:2410.13504v3), §2.1, proof of Lemma 2.1.4, uses the
splitting of a reducible restriction to the connected Levi. Here the
inclusion $j$ and its translate $\rho(\epsilon)j$ exhibit this direct sum
by `Tempered.ConjugatePieces`. The coordinate construction applies to any
index two subgroup with a reflection in the other coset.

`Component.Reflection.first` is the first coordinate of the inverse of
$(x,y)\mapsto jx+\rho(\epsilon)jy$. Applying it after $\rho(\epsilon)$
recovers $y$, since $\epsilon^2=1$. For $h$ in the subgroup the first
summand transforms by $\sigma(h)$ and the second by
$\sigma(\epsilon h\epsilon)$. This proves equivariance of `projection`.
`first_eq` gives equality of the underlying projections across changes of
representation that preserve the inclusion and the action of the reflection.

For any functional $\ell$, `expand` expresses it through this projection
and its translate, with coefficients $\ell j$ and $\ell\rho(\epsilon)j$.
If the Whittaker subgroup lies in the index two subgroup and the reflection
preserves its character, `expand_whittaker` identifies both coefficients
as Whittaker functionals on the same constituent. This formula includes
vanishing coefficients. For a reflection in the Levi, `leviProjection`
transports the equivariance across `leviSwap` for use in `Component.project`.
