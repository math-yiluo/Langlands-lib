# Restricting the stable Borel pair to the Levi

The theorem `leviSemisimpleDescent` proves
[`LeviSemisimpleDescentStatement`](SemisimpleRestriction.md). It uses
the geometric definition of twisted semisimplicity in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.3, p. 5, in the setting of constant terms of I.3.1, pp. 56–57.

## The restriction step over an algebraically closed field

The private lemma `LeviSemisimpleDescent.restrictPair` works over an
algebraically closed field. Let $G$ be connected reductive with a
Borel pair $B,T$, and let $a$ be an automorphism of $G$ preserving both
$B$ and $T$. Let $M\to G$ be a closed subgroup carrying an automorphism
$r$ compatible with $a$. Suppose $M$ represents the centralizer of a
cocharacter $\chi$ of $G$ whose image lies in $T$. Then the pullback
$M\times_G B$ and a factorization of $T$ through $M$ form a Borel pair
of $M$ preserved by $r$, with the same automorphism of $T$.

The maximal torus $T$ equals its own centralizer, and $\chi$ factors
through $T$, so $T$ lies in the centralizer of $\chi$, which is $M$.
It therefore factors through $M$ and remains a maximal torus there.
The image of $\chi$ lies in $T$ and hence in $B$. The torus centralizer
intersection theorem `IsSplitTorus.isBorelSubgroup_centralizerIntersection`,
applied to the split torus $\mathbb{G}_m$ and $\chi$, then shows that
the pullback of $M$ and $B$ is a Borel subgroup of $M$. The proof uses the actual pullback of the two
inclusions. The private lemma `LeviSemisimpleDescent.intersection`
applies functoriality of this pullback to the two compatible
automorphisms and to their inverses, which gives an automorphism of the
intersection. Cancellation against the inclusion of $M$ shows that the
induced torus automorphism is still the given one.

## The main proof

Let $p$ be the ambient image of the Levi point $y$. Over the algebraic
closure choose a Borel pair $B,T$ preserved by the adjoint automorphism
at $p$, using the strongly regular model. By `adjointPower.exists_inner`
some positive power of this automorphism is inner. The
[invariant cocharacter construction](InvariantBorel.md)
`InvariantBorelDirection.exists_of_inner_power` then gives a fixed
cocharacter defining $B$ with centralizer $T$. The full fixed group of
the adjoint automorphism is represented after base change by the base
change of the centralizer model, and this model is commutative. Hence
`InvariantBorelDirection.fixed_le_torus` places that fixed group in $T$.

By `LeviCoordinates.exists_invariantCocharacter`, the Levi is defined
by a central cocharacter of the Levi fixed by its twist. Being central,
it is still fixed after conjugation by $y$. The square `leviSquare`
implies that its image in the ambient group is fixed by the adjoint at
$p$. After base change this image therefore lies in $T$. Its centralizer
is the given Levi, by `leviRepresents` and base change for dynamic
centralizers. The restriction step applies to this cocharacter. It
produces the Borel pair of the Levi and both squares required by
`TwistedSemisimple`.
