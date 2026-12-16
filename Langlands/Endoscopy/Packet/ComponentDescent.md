# Character descent through a component projection

`BlockProjection.Respects.factor_iff` gives the finite character argument used in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, proof of Theorem C.4.3, p. 174](https://arxiv.org/abs/2410.13504v3). For the surjection of full component quotients from `ComponentProjection`, a complex character factors uniquely through the new quotient if and only if

* its value on every deleted generator is one, and
* any two surviving generators made isomorphic in the new family have equal old values.

In particular a length-two deletion tests triviality, while shortening into a previously occurring length tests agreement with that block. The result applies also to projections deleting multiple occurrences.

The forward implication follows by evaluating the projected character on the generators. For the converse, `characterParity` expresses a character on a vector space over $\mathbf F_2$ by a linear functional. The value is $-1$ exactly where the functional is one. Precompose the old functional on occurrence coordinates with zero insertion. Inserting zeros after projecting leaves the old functional unchanged because the deleted generators have trivial character. Thus the new functional kills the all-ones vector, and agreement on isomorphic generators makes it vanish on the other defining relations. Descend this functional, then compose with the nontrivial character of $\mathbf F_2$. The resulting character pulls back to the original one. Uniqueness follows by surjectivity. This calculation does not assert that a packet contains a representation with the resulting character.
