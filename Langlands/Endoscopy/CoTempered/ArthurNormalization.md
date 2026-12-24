# Arthur's normalization for twist-stable irreducible representations

`twistStableNormalization` proves `TwistStableNormalizationStatement` by
packaging the given intertwining linear equivalence as a representation
equivalence and applying `MixedOperators.exists_arthurNormalized`.
The latter constructs the action in
`MixedOperators.ArthurNormalized` on any smooth irreducible representation
$\pi$ of $\mathrm{GL}_N(E)$, $N>0$, equipped with an isomorphism to its
pullback by the pinned twist $\theta$ of a continuous involution $\sigma$.
The character $\psi$ is nontrivial, unitary and $\sigma$-invariant. This
implements the standard module construction in Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, §1.4, arXiv:2410.13504v3. The hypothesis of twist stability
is on the representation itself. There is no parameter hypothesis here.

## Stability of the standard module

`cuspidalEmbedding` supplies admissibility, so `glRegularLanglandsExhaustion`
gives a standard module $I(d)$ with irreducible head $\pi$. Its tempered
blocks have strictly decreasing real exponents $s_i$. `pinned_standard`
applies `pinnedPullback` to $I(d)$ using `yEquiv` for the real exponent
model. This gives a standard module $I(e)$ isomorphic to $I(d)\circ\theta$.
The blocks of $e$ are the reversed blocks pulled back by their respective
pinned twists. Pullback by these continuous group isomorphisms preserves
irreducibility and temperedness. The exponents $-s_{r+1-i}$ for $r$ blocks
in one-based indexing are again strictly decreasing.

The pullback of a quotient map $I(d)\to\pi$, followed by the inverse of the
given isomorphism $\pi\to\pi\circ\theta$, realizes $\pi$ as a quotient of
$I(d)\circ\theta$ and hence of $I(e)$. In `stable_standard`,
`glRegularLanglandsDataUniqueness` now matches the two ordered sets of data.
The isomorphism of their standard modules, composed with the inverse of the
pullback identification, yields $I(d)\simeq I(d)\circ\theta$.

## Normalization and descent

The classification uses blocks in universe `max u l`, whereas
`ArthurNormalized` requires blocks in universe `l`. `exists_realization`
changes the carriers of the blocks and `yEquiv` gives an equivalent induction
$J$ in the required complex exponent model. Transport the twisted equivalence
and the irreducible head to $J$. In `scalar_standard`, conjugating by the
same equivalence reduces scalarity of equivariant automorphisms of $J$ to
`StandardEndomorphism.scalar_standardModule` on $I(d)$.

`temperedInductionWhittaker` gives a nonzero functional spanning the
Whittaker line of $J$. The pinned twist preserves the upper unipotent
subgroup and its character by `entrywiseCharacter_upperTwist` and the
invariance of $\psi$. Consequently `whittakerNormalization` rescales the
twisted equivalence to an involution $W$ fixing the functional. For the
projection $q$ onto the irreducible head, admissibility and
`exists_smul_eq_of_isIrreducibleHead` give the spanning property of $q$ in
$\operatorname{Hom}(J,\pi)$. Thus $q$ satisfies `IsStandardProjection`.
`standardDescent` supplies the intertwining action $A$ on $\pi$ and the
relation $Aq=qW$ used in `ArthurNormalized`.
