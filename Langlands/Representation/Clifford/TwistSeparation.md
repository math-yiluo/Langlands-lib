# Uniqueness from separating self-twists

`equivTwistOfConj` packages the action of a group element as an
equivalence with a character twist when conjugation by that element
has the prescribed scalar effect on the action.

`nonempty_equiv_of_separating_twists` takes two irreducible complex
representations of \(G\) with the same scalar action on a subgroup
\(Z\) and a nonzero intertwiner on restriction to a normal finite-index
subgroup \(N\) containing the commutators. The finite-index twist lemma
gives an equivalence with a character twist by a character trivial on
\(N\). Evaluating the equivalence on a nonzero vector shows that the
character is also trivial on \(Z\), since the common scalar there is a unit.

The image of the group homomorphism \(\psi\) consists of characters that
are trivial on \(ZN\), with common kernel \(ZN\). They give self-twists of the
second representation. Finite abelian duality on \(G/ZN\) shows that the
twist character is in the image of \(\psi\). Composing with the inverse
self-twist equivalence gives the equivalence of the original representations.
