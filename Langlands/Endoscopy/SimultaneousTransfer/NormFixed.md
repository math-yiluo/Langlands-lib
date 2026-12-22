# Fixed pairs in a twisted norm chart

For the norm coordinates of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.8, pp. 11–12, consider the
strong regularity condition on the source side of I.2.4, pp. 34–35.
Let $T$ be the pinned torus, $e$ the origin, and $a$ its adjoint
automorphism. The following construction detects the failure of the
sufficient condition that every geometric point of the full twisted
centralizer of $te$ lies in $T$.

`NormChart.fixedPairs` is the equalizer in $T\times G$ of the maps
$(t,g)\mapsto t a(g)t^{-1}$ and $(t,g)\mapsto g$. Its open subset
where $g$ lies outside $T$ is constructible by Noetherianity. The
projection to $T$ has finite type, so Chevalley's theorem makes the
image constructible. Over an algebraically closed field, a point in this
image lifts to a rational point of the open subset in its fiber. The
closed torus inclusion also detects membership on these points. Thus
`NormChart.bad_constructible` identifies the geometric points of this
image exactly with the parameters admitting a fixed element outside $T$.

Over an algebraically closed field of characteristic zero,
`NormChart.regular_of_fixed` constructs a regular model at each
parameter satisfying the sufficient condition. The fixed subgroup
scheme is smooth by Cartier's theorem and therefore reduced. Containment
on geometric points now gives a factorization through $T$ as a closed
subgroup, so the full fixed group is commutative. Its identity component
is a smooth connected closed subgroup of a split torus. It is
diagonalizable, and smoothness and connectedness imply that its finitely
generated character group is free. Thus the identity component is a
torus. The [pinned Borel pair](NormCocharacter.md) gives semisimplicity.
The argument allows a disconnected full centralizer.
