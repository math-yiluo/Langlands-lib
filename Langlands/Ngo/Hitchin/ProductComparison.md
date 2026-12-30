# From diagonal arrows to a homeomorphism of stack point spaces

This is a criterion for the last step of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 4.15.1, pp. 85–86. Take a product
presentation `b` of a functor $p:S\to T$. In the application $S$ is the
category of factors, $T$ is the groupoid of Higgs pairs with prescribed
characteristic, and $p$ glues modifications and twists by a global torsor.
The presentation describes the arrows between $p(x)$ and $p(y)$ by
diagonal arrows from $x$ to $y$ and supplies essential surjectivity of $p$.

`QuotientPoints` specifies objects $Q(x)$ of a putative quotient $F$ over
the base field $k$, covering all objects there up to isomorphism, and
bijections from the diagonal arrows to the arrows between $Q(x)$ and
$Q(y)$. `Gluing` compares a given functor $g$ out of $F(k)$ with $p$
followed by a specified equivalence $e$. It requires objectwise
identifications $g(Q(x))\simeq e(p(x))$ which intertwine the two images
of each diagonal arrow. These conditions concern only the base field.

The arrow formula calculates the map on morphisms between represented
objects as a composite of bijections (`map_bijective`). Replace $F(k)$ by
the equivalent category on labels $x$ with arrows those between $Q(x)$.
The composite with $g$ is fully faithful by this calculation and
essentially surjective by the objectwise identifications and the cover
property of $p$. Cancelling the equivalence gives `isEquivalence` for $g$.

`Representatives` asks for a family in $F$ on a proper scheme which meets
every orbit. For each label $x$ there must be a label $y$ with a diagonal
arrow to $x$ and a rational fibre isomorphic to $Q(y)$. The image of this
arrow in the groupoid gives the missing identification with $Q(x)$. Thus
the family yields a `ProperFamily F`.

In `product_homeomorphism`, $k$ is algebraically closed, $e$ is
`higgsFiberAtParameter` and $g$ is the component of a given strong
transformation $\zeta:F\to\mathcal M_a$ on the identity test. Assume the
above comparisons and representatives, and assume both stacks are
separated Deligne–Mumford and locally of finite type. The proper family
criterion gives properness of $F$. Applying
`Stacks.properDMHomeomorphismStatement` to the equivalence over $k$ then
gives a homeomorphism on point spaces induced by $\zeta$ and properness of
$\mathcal M_a$. This criterion leaves the construction of the reduced
quotient, the transformation, their comparison with the diagonal arrows,
the representatives and the stack geometry hypotheses to the application.
