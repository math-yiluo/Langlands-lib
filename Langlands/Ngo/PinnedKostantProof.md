# The pinned Kostant section and the Weyl cover of its base

`Langlands.Ngo.pinnedKostant` proves
[`PinnedKostantStatement`](PinnedKostant.md). The common base of the two
constructions is the twist of the split Cartan quotient in Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), [§1.3.3, including (1.3.4), p. 11](https://doi.org/10.1007/s10240-010-0026-7).

## The maps over the field

Let $D$ be a finite reduced based root datum. Assume that $k$ is a field
of characteristic zero or characteristic greater than twice `coxeterBound D.base`.
By `goodCharacteristic_split_iff` the same bound holds for `splitPinning D k`.
`chevalleyRestriction` gives the restriction isomorphism from adjoint
invariants to Weyl invariants for this pinning. Its inverse followed by
inclusion into functions on the Lie algebra defines the pullback of
$\chi$ in `characteristicMapOf`. For this $\chi$, `kostantSection`
gives the inverse $\epsilon$ to its restriction to the Kostant slice.
Both maps are fixed before introducing the scheme $S$ over $k$ or the
right étale torsor $\rho$ of based automorphisms.

## Descent to the same quotient

For each $S$ and $\rho$, `ToralTwist.exists_of_descent` applies
`affineTwist` and `twistMap` to construct the toral twist.
`PinnedForm.exists_of_descent` also uses `groupTwist` to obtain a group
with the prescribed pinned transitions.

Now take **any** toral twist $A$ and pinned form $B$ for these data.
`pinnedForm` proves that $B$ is relatively quasi-split, so its reductivity
gives affineness over $S$. The split group is affine over $k$, and its
pullback is affine over $S$ by stability under base change. Thus
`GroupScheme.Lie.relativeVector` supplies Lie scheme models for all three
groups. With these models, `PinnedForm.kostantPair` descends the two
field maps using `splitOuterAction` and the identification of the pinned
root datum with $D$. The descended maps have the prescribed expressions
in each frame of $\rho$. Their section identity follows from
`ToralTwist.KostantPair.section_comp`.

On the same $A$, `toralTwistCover` proves that the map to the quotient is
finite, flat and surjective, and étale over the open where the discriminant
is invertible. `toralTwistWeyl` supplies a finite étale group scheme $W$
and its action. For this $W$, `toralTwistTorsor` gives simple transitivity
on lifts over that open. The cover properties allow étale local lifts by
`ToralTwist.locally_lifts`. Finally `toralTwistInvariants` identifies
functions on the quotient with $W$-invariant functions on the twisted
Cartan after every base change $T\to S$, using that same action.
