# Splitting a Cartan at a regular Levi element

Let $P$ be a parabolic pair in $G$ with Levi $MA$. Assume
`IsConnectedRealPoints` for $G$. Suppose $z\in MA$ is regular in $G$ and
fixes a theta-stable Cartan $H$ pointwise under the adjoint action. Then
`exists_cartanLeviSplitting` gives a theta-stable Cartan $T$ of $M$ fixed
pointwise by the $M$-component $m$ of $z$, and a real linear isomorphism
$e:\mathfrak a\times T\to H$. The predicate `IsCartanLeviSplitting`
says that $e$ is addition in the ambient associative algebra.

The proof derives regularity of $m$ from `abs_weylDiscriminant_levi` and
`leviGroup_isRegular_iff`. The zero Levi is of inner type, so the fixed
algebra of $m$ is a Cartan $T$. On the zero Levi algebra the action of
$z$ is the action of $m$. Hence $T$ is the inverse image of $H$ under
inclusion, since $H$ is the full fixed algebra of $z$. This gives theta
stability. `exists_cartan_sum` constructs the Cartan obtained by adjoining
$\mathfrak a$ to $T$. It too is fixed by $z$, hence equals $H$.

For any such splitting, `cartanSlice_eq` uses commutation of the two
summands to factor the exponential of $e(a,t)$ as $\exp_M(t)\exp_G(a)$.
`zeroLeviPart_mul_cartanSlice` then shows that multiplying $z$ by this
exponential multiplies its zero Levi component by $\exp_M(t)$.
