# Invariants and arbitrary base change for a finite group

Let a finite group $G$ act linearly on an $R$-module $M$, with $R$ commutative and
$|G|$ a unit in $R$. Let $S$ be any commutative $R$-algebra. Suppose an
$S$-linear isomorphism $e:S\otimes_R M\to N$ takes the action on the second
factor to the specified action on $N$.

`Langlands.LinearAlgebra.InvariantsBaseChangeStatement` asserts that there is an
$S$-linear isomorphism $S\otimes_R M^G\to N^G$ sending $s\otimes m$ to
$e(s\otimes m)$. The compatibility is an equality in $N$. Allowing a chosen
$e$ accommodates tensor reassociation when extending a module of one-forms.
There is no flatness or finiteness condition on $S$, nor a freeness condition on $M$.

This is a derived algebraic lemma. The averaging projection
`Representation.averageMap` splits the inclusion of $M^G$ by
`Representation.averageMap_invariant` and `Representation.averageMap_id`.
Scalar extension preserves this splitting, and the finite sum defining the
projection transports by $e$ to averaging on $N$. Its image therefore gives the
claimed comparison, even at points on the branch divisor of a Weyl quotient.
