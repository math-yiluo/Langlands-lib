# Splitting a patch into components

Consider a span $U\leftarrow K\to D$ over $S$. Suppose $D$ is a disjoint
union of $V_x$ and $K$ is a disjoint union of $W_x$ with the same index set.
Take maps $b_x:W_x\to V_x$ commuting with the inclusions and the arrow
$K\to D$.

For a pseudofunctor $F$ on schemes over $S$, `Coproduct.IndexedPatch`
is a comma category. Its objects consist of one object on $U$, an
object on each $V_x$ and an arrow on each $W_x$ from the restriction of
the common object to the restriction of the corresponding component
object. For groupoid fibres these arrows are isomorphisms.

`splitPatch` restricts a patch for the original span to these data.
`compareLeft` and `compareRight` use the composition isomorphisms of
$F$ to compare the two ways of restricting to $W_x$. On morphisms the
functor keeps the common arrow and restricts the other arrow to each
component.

`splitEquivalence` assumes fppf descent for the pseudofunctor with
morphism universes raised by `PseudofunctorHomLift.homLift`. This is
the form used for the classifying and quotient stacks. The result
follows from `Coproduct.restrict_isEquivalence` on both disjoint unions.
The proof transports each restriction equivalence through the
equivalences `ULiftHom.equiv` on its source and component fibres.
Mathlib's equivalence criterion for `Comma.map` then applies.
