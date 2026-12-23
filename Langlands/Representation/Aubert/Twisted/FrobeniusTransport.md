# Component transport in normalized Frobenius reciprocity

For a parabolic decomposition $P=M U$ and Levi coordinates $b:B\to M$,
`coarseAdjunction` composes normalized Frobenius reciprocity with the
pullback equivalence along $b$. It relates `coarseJacquet` and
`coarseInduction`, so both operations use representations of $B$.
This is an internal calculation for passing from Jacquet comparison to
induction comparison in the setting of AGIKMS, Appendix B, §B.2.

`coarseAdjunction_eval` gives the transpose of $f:r_P X\to Y$ at $x,g$
as $f([g x])$. The counit takes the class of an induced function to its
value at the identity. Under a compatible pair of automorphisms of the
ambient and Levi groups, `LeviCompatibility.counit` proves that the counit
commutes with component transport by evaluating this formula on quotient
generators. The inverse automorphism fixes the identity.

`LeviCompatibility.transpose` applies to two pairs of representations and
transports between them. If the square on Jacquet restriction commutes up
to a scalar $z$, the square for the two transposed maps commutes up to the
same scalar. Evaluating at $g$ reduces the calculation to the original
square on the class of $\theta^{-1}(g)x$ and the intertwining law for the
ambient transport. No finite-order condition on $\theta$ is needed here.
