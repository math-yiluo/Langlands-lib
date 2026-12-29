# Frame lifts under a change of test scheme

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), uses the quotient of the framed group
by change of trivialization at the mark. The calculation here concerns
how the lifts defining the frame torsor vary with the test scheme.

Let $f:S\to T$ be a map of tests and $Q$ an object over $T$. A lift of
$f^*Q$ on $z:Z\to S$ consists of a chart point and an isomorphism from
the chart object at that point to $z^*(f^*Q)$. For a specified composite
$w=fz$, `transferLift` postcomposes this isomorphism with the comparison
$z^*(f^*Q)\simeq w^*Q$. The chart point is unchanged. This construction
agrees with the change of test for point fibres, so it commutes with
restriction to further tests over $S$.

Naturality of the comparison gives compatibility with an isomorphism of
objects over $T$. Its unit law identifies transfer for an identity map
with the action of the identity comparison. Associativity gives the
composition law. Transfer for a composite agrees with first passing from
the direct pullback to the iterated pullback and then transferring in
two steps.

`transferFrame` implements this operation for the Picard groupoid at
a field-valued parameter with a represented framed group. The comparison
isomorphism cancels when one transferred identification is composed with
the inverse of another. Applying the chart label therefore gives exactly
the original frame difference, as proved in `transferFrame_difference`.
