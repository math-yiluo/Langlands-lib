# Determining the rank-two central character

`kpRankTwoCentralCharacterAgreement` proves
`KPRankTwoCentralCharacterAgreementStatement`. The proof combines the
Hilbert space central character construction with rigidity of Hecke
characters and the idelic commutator formula for the twist-zero cover.

## Restriction to scalar powers

Apply `nonempty_kpDiscreteCentralCharacter` to each discrete subspace.
The resulting characters $\chi$ and $\eta$ act by scalars and are trivial
on central elements of the automorphic subgroup. Compose each with the
continuous corrected scalar power homomorphism $L$ into the centre. On a
principal idele this homomorphism agrees with the rational splitting at
the scalar matrix of the $n$-th power. Both composites therefore descend
to Hecke characters.

At each finite place with a common irreducible component,
`adelicScalarPower_twisted` identifies the image under $L$ of an inserted
local unit of the field with the insertion of the local scalar power lift.
By `kpL2RightAction_scalar_eq_of_isotypic` its two scalar actions agree.
The lemma `equal_on_ideles` transports this comparison to the finite
components of the Hecke characters. Their ratio depends only on the
exceptional finite places and the infinite places. The diagonal is dense
in that product by weak approximation, and the ratio is one there.
Consequently $\chi$ and $\eta$ agree on every $L(b)$.

## Passing to the full centre

The projection of a central element $z$ is scalar, since the projection
is surjective. Let $x$ denote its scalar idele. In `central_projection`
we commute $z$ with lifts of diagonal matrices. The idelic commutator
formula on a tuple supported in one coordinate tests the inverse Hilbert
pairing against $x^2/x=x$ in rank two at twist zero. In particular $x$
pairs trivially with every principal idele. By the orthogonality theorem
`forall_ideleHilbertPairing_principalIdele_eq_one_iff`, $x$ is the product
of a principal idele and an $n$-th power $b^n$. Thus $zL(b)^{-1}$ is
central with rational projection.

For a central element with rational projection, dividing by the split
rational lift leaves a coefficient. The coefficient is central, so the
split rational lift itself is central and belongs to the automorphic
subgroup. Its character value is one. On the coefficient, genuineness
forces both characters to have the prescribed value, as seen by applying
the scalar actions to a nonzero vector in each subspace. This proves
`equal_above_rational`. Combining it with agreement on $L(b)$ proves
agreement on $z$, giving the required common character.
