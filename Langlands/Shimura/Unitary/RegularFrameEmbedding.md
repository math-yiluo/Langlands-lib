# Right multiplication in a regular frame

Let $V$ be a vector space over an extension $L/F$ with commuting actions of an $F$-algebra $A$ and a commutative $F$-algebra $S$. A `RegularFrame` identifies $V$ with $L\otimes_F A$ so that $A$ acts by left multiplication.

Evaluation at the image of the unit gives a right multiplier for every operator from $S$. The formula follows first on simple tensors by commutation, then on sums by linearity. Composition reverses products of right multipliers, and commutativity of $S$ therefore gives an algebra homomorphism. Its scalar extension is injective whenever the scalar extension of the operator action is injective, since the right multiplier recovers the operator on every vector.

When $L$ is identified with a completion and the two actions agree on a common number field $K$, conjugating the scalar extension by the tensor comparison gives `RegularFrame.centerMap`. Its value at $1\otimes s$ is determined by the action of $s$ on the framed unit. This supplies the input for `PlaceTensorEmbedding` from a regular representation.
