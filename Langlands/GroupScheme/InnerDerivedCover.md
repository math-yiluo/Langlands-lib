# Lifting an inner identification to simply connected derived covers

`Langlands.GroupScheme.innerDerivedCover` proves
`InnerDerivedCoverStatement`. The proof keeps track of both projections
$C\to G$ and $C'\to H$ from the simply connected derived covers.

## The unique compatible lift

Over a field, an isomorphism $G\simeq H$ transports the represented
derived subgroup onto the other derived subgroup. Compare their
representatives and use `IsSimplyConnectedCover.isoOver` to lift this
comparison. The lift is unique since the target derived inclusion is
monic and the simply connected cover satisfies its universal property.

The covers remain simply connected derived covers after field extension.
The lemma `square_iff` converts commutativity on all test schemes into
commutativity after base change. In one direction it evaluates the local
equation at the universal point, and in the other it transports an arbitrary
point by `coverPointsEquiv`. Thus the field calculation gives a unique
compatible `LocalGroupIso` on each field cover.

## Lifting conjugation

Let $q:G\to A$ be an adjoint quotient. Its map on derived groups is a
central isogeny, and $A$ is perfect, so this map is $D\to G\to A$ for
the given derived subgroup $D$. As $C$ is also perfect, composing with
$C\to D$ gives a central isogeny $C\to A$.

Take the images in $A$ of all the given conjugating points. Lift this
finite family to $C$ over one finite Galois extension $E/k$ containing
$L$. For each automorphism of $E/k$, select the lift indexed by its
restriction to $L$. Projected to $G$, the lift acts by the required
conjugation because the kernel of $q$ is central. The compatibility of
Galois arrows with refinement identifies the resulting local action on
$G$ with the change of identification under the automorphism.

Finally, precomposing the lifted identification by conjugation and
pulling it back by the Galois arrow give two lifts over that same changed
identification. Uniqueness identifies them, giving the discrepancy equation
on $C$ without any assumption about the products of the chosen lifts.
