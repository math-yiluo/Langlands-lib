# Fixed groupoids and transporter weights around one cycle

`Langlands.GroupoidCardinality.CycleStatement` isolates the counting step
for one Frobenius orbit in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§8.4.2–4, pp. 154–155. The fixed object and mass conventions are
those of §8.1.3, p. 137. The statement for arbitrary functors of groupoids
is a categorical generalization derived from this setting.

Number the factors from $0$ to $d$. Write $F_i$ for the functor along edge
$i\to i+1$ and $T$ for the last edge $d\to 0$. The functor `Cycle.shift`
applies each edge functor to the coordinate at its source and places the
result at its target. Thus a fixed object consists of a tuple $x$ and
isomorphisms $u_{i+1}:F_i x_i\to x_{i+1}$ and $u_0:T x_d\to x_0$.
The functor `Cycle.path` to position $i$ composes the first $i$ edges.
The arrow `Cycle.partialArrow` starts with $p_0=1_{x_0}$ and has
$p_{i+1}=u_{i+1}\circ F_i(p_i)$. The return functor `Cycle.loop` follows
the path to $d$ by $T$, with comparison `Cycle.round` given by
$u_0\circ T(p_d)$. For $d=0$ these reduce to $T$ and $u_0$.

The asserted equivalence of fixed groupoids comes with a natural
isomorphism from its underlying object functor to evaluation at $0$.
This isomorphism intertwines the return structure arrow and `Cycle.round`.
The reason is that a morphism at $0$ propagates uniquely along the first
$d$ edges using the structure isomorphisms. The last compatibility is
precisely the relation for a morphism of return objects. Conversely the
successive path images of a return object give a tuple with identity
comparisons up to the last edge.

For a characteristic-zero field $K$, let each $w_i$ be a functor to the
one-object groupoid of $K^\times$. Assume that moving an arrow along any
edge preserves its weight, including along $T$. The assertion supplies an
invariant weight on return objects evaluating $w_0$ on their structure
arrow, viewed in $K$. Its pullback has value $\prod_{i=0}^d w_i(u_i)$.
Indeed, composition multiplies arrow weights, and the weight of the
comparison at zero cancels by compatibility and commutativity. If the
return fixed groupoid is finite in the sense of `IsFinite`, so is the
shift fixed groupoid and their weighted cardinalities agree. No finiteness
of the original factors is assumed.
