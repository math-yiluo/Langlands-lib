# Lifting the opposite induction comparison on exchanged supports

Let $R,Q$ denote two parabolic decompositions with the same full Levi $M$ in a
group $G$ with open subgroup $K$ of index two. Take $Q$ opposite to $R$ for the
application to AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Theorem B.2.3(5) and Proposition B.3.2(2b).
Opposition is used in obtaining the connected comparison, which is an input here.
The construction applies to any pair with such a comparison.

Write $T_G,T_M$ for the signed full terminal functors in degrees $k,l$, and
$T_K,T_{M\cap K}$ for the connected ones. All inductions use the positive
half-modulus. In the case of a Levi meeting both components, take the outside
involution in $M$. If $B$ models the first summand of $A|_{M\cap K}$ with the
second its translate, `Parabolic.oppositePair` turns
$$
 T_K I_{R\cap K}^K B \simeq I_{Q\cap K}^K T_{M\cap K} B
 \quad\text{into}\quad
 T_G I_R^G A \simeq I_Q^G T_M A.
$$
Indeed the first model of $I_R^G A$ is given by `inducedPair`. Apply `mapModel` on
the Levi and then `inducedPair` for $Q$ to get the target model.
`TerminalData.compareIso` applies `mapModel` on $G$ and extends the connected
comparison by the two outside operators. This uses their actual signs, including
orientation reversal in the terminal complexes of §§B.4–B.5. No equality between the
two orientation characters or parity restriction on the degrees is required. The
degrees must allow the displayed connected isomorphism.

`oppositeRestriction` specializes to irreducible $A$ with a nonzero proper
subrepresentation of its restriction. `restrictionPair` gives the model with this
choice, and `firstObject` supplies its smooth structure. For a prescribed irreducible
full target $X$ with a proper nonzero constituent $U$ of the restriction,
`TerminalData.assignedPair` extends $T_{M\cap K} B\simeq U$ to $T_M A\simeq X$.
`oppositeAssigned` applies normalized induction to this full isomorphism and
postcomposes the comparison. This identification uses reducibility on both sides.

For $M\le K$, `oppositeInside` uses the models `inducedInside` for $R,Q$ and
extends the comparison on functions supported on $K$. The connected target
coefficient is supplied with the comparison. In each construction the resulting
isomorphism belongs to the category of smooth representations of $G$.
