# Descent with connected full centralizer

The two component denominators in J. Arthur, *A stable trace formula II.
Global descent formulas*, §2, p. 25, (2.8) and (2.9), use respectively a
quotient of rational points and rational points of a quotient. This module
computes both orders when the full centralizer in question is connected
reductive. The comparison of subgroup models for descent here takes the
central quotient map to be the identity.

Let $x\in Q(F)$ with $Q$ connected reductive. Write $C$ for the chosen
closed representative of the full point centralizer. If $j:M\to Q$
represents the same functor, `ConnectedCentralizer.fullIso` identifies
$C$ with $M$ over $Q$ by uniqueness of a representative. In particular,
connected reductivity transfers from $M$ to $C$.

In characteristic zero, assume that $C$ is connected reductive. Then
`neutralIso` is the inclusion $C^\circ\to C$ viewed as an isomorphism.
It follows that the neutral centralizer represents the full centralizer
functor. Pulling back along the identity preserves this functor, so
`descendantIso` identifies the group used in descent with $M$. Its
composition with $j$ is precisely the inclusion used by the descent map.

For a smooth connected affine group $H$ over a field, the projection of
any `Components.Model H` has kernel all of $H$, because the identity
component inclusion is an isomorphism. The projection is therefore the
constant identity section. Flatness and surjectivity make it an
epimorphism on schemes over the base, so cancellation gives equality of
the identity map of the quotient and its constant identity map. Hence its
rational points form a singleton. Applying this argument to $C$ gives
$|(C/C^\circ)(F)|=1$. The injection `componentMap` then gives
$|C(F)/C^\circ(F)|=1$ as well. This is `component_card`.
