# Power convergence, closed subgroups and the Jordan decomposition

`semisimpleCharacter` proves
[`SemisimpleCharacterStatement`](SemisimpleCharacter.md) by applying
`semisimpleCharacterOfTorus` to `torusExponential` and `exponentialNaturality`.
The character test and strict radius estimate use the given splitting
extension of the torus. The matrix equivalences below do not require a
splitting extension.

`isTopNilpotent_iff_of_closed` proves the matrix criterion is invariant
under a closed immersion. Restrict representations for the forward
implication. For the converse, express a given subgroup representation as
a subquotient of an ambient one by
`Chevalley.hasAmbientSubquotients_of_isClosedSubgroup`. On differentials,
write $A$ for the ambient matrix, $B$ for the intermediate matrix and $Z$
for the quotient. Differentiating the two intertwiners gives $CB=AC$ and
$DB=ZD$ with $C$ injective and $D$ surjective. Choose a left inverse $L$
of $C$ and a right inverse $R$ of $D$. Then
$$Z^l=D(L(A^l C))R.$$
Continuity of rectangular matrix products proves the claim.

`isTopNilpotent_iff_semisimple` uses the functorial Jordan decomposition of
the Lie element in each representation. Write $A=N+B$ where $N$ is
nilpotent and commutes with $B$. If $N^m=0$, the binomial formula for
$(N+B)^l$ has only the terms indexed by $0\le k<m$ for $l\ge m$. For
fixed $k$, the factor $N^k B^{l-k}$ tends to zero if $B^l$ does. The
binomial coefficients are bounded by one in the local field norm, so the
sum tends to zero. The converse follows by adding $-N$ to $A$.

`semisimpleCharacterOfTorus` uses the maximal torus theorem for the
singleton consisting of the semisimple part. For any closed torus and
lift as in the statement, the two preceding equivalences turn the
ambient power test into the torus power test. The group bound passes to
the torus by `ExponentialNaturalityStatement`. The character equivalence
and strict radius now follow from `TorusExponentialStatement`.
