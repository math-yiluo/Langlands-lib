# Whittaker descent on the ordinary Arthur plane

For the ordinary degree-two comparison in AGIKMS §5.4, the input is
the representation of the exchanged row. Let $I$ denote its normalized
Borel induction after normalized Jacquet restriction. The definition
`PadicPlane.Charts.WhittakerQuotient` gives sufficient conditions for
`Charts.Plane`. It requires trivial scalar action on the input, distinct
input and output models up to isomorphism, and Whittaker normalization
of the input extension and an operator on $I$ for the same character.
A surjective intertwiner from $I$ to the output must carry that operator
to the output extension. The normalization hypotheses include existence
and uniqueness as in `TwistedGL.IsWhittakerOperator`.

Here is the internal argument for `plane_of_whittaker`. Multiplying on
the right by $g^{-1}$ and computing the four matrix entries gives
$\theta(g)=\det(g^{-1})g$ for the pinned twist of $\mathrm{GL}_2$.
The input action therefore agrees with its twist. For any such action
the identity intertwines the twist and fixes a nonzero Whittaker
functional supplied by the normalization hypothesis. Uniqueness forces
the normalized operator to be the identity.

It follows from `GLComplex.plane_op` that the chain operator is the
identity in every degree. To see that a particular cut term has action
fixed by the twist, `GLComplex.plane_term_fixed` inserts a vector in
that coordinate, uses equivariance of the chain operator, and projects
back to the same coordinate. Applied to the complete flag this proves
the required equality of actions on $I$. Uniqueness now gives the
identity operator on $I$, and surjectivity gives the identity extension
on the output. The same quotient map exhibits the output as a
subquotient of $I$. This argument requires no Whittaker functional on
the output.
