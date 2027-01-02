# A strictly Galois-stable norm for the full fixed extension

`Langlands.Stabilization.Descent.particularTarget` proves
`ParticularTargetStatement` of `ParticularInclusion`. This is the torus
calculation used in the geometric inclusion test for MW VII.9.7. It derives
from the full fixed extension of the pinned twist (the convention of MW
III.6.2) and the matrix and pinning results below. The conclusion concerns
stability of the graph of the norm. Existence of a rational origin and the
subsequent passage to regular matches are separate issues.

Fix the given source chart over a field of characteristic zero. Write
$U$ for its ambient matrix dual, $V$ for the dual of the datum, $c$ for
the matrix of the pinned twist, and $u_w$ for the ambient Weil section.
The equality `Source.actual` transports both fixed-extension hypotheses
simultaneously to this chart, including its particular cocycle and datum.
Since $u_w$ commutes with $c$, the full fixed extension contains $(u_w,w)$.
Likewise every matrix in $U$ commuting with $c$ belongs to $V$, by applying
the same hypothesis over the identity of the Weil group.

## Realizing the action on the target

The closed representation gives algebraicity of $U$. Complete reducibility
in characteristic zero gives stable complements of all invariant subspaces.
The unipotent normal subgroup criterion `eq_one_of_unipotent_normalized`
then excludes nontrivial normal unipotent subgroups. The datum identifies
$V$ with the identity component of the twisted centralizer. Applying
`twistedMatrixCentralizer` to the semisimple matrix of the datum gives
algebraicity and the same unipotent subgroup condition for $V$.
Thus `exists_matrixGroup` gives a closed connected reductive realization
of $V$ over the complex numbers.

Choose a pinning of that group. The matrices $u_w$ normalize $V$, so
`matrixOuter` sends them to an action $f$ on the based root datum.
By `Source.Ready`, $u_w=1$ whenever the ambient star action of $\rho(w)$
is trivial. In particular $f$ factors through the ambient star image.
In `factorStar`, an open subgroup in the kernel of the ambient star action
and density of $\rho$ show that every element of this image is attained by
a Weil element. Descending $f$ through that surjection gives an action of
the absolute Galois group whose kernel contains the open subgroup.
`exists_finiteStage` therefore realizes this action at a finite Galois stage.

Apply `quasiSplitDual` to this finite action and `EndoscopicDescent.rational_geometric`
to choose a rational splitting of the resulting quasi-split group $H$.
For each $w$, the description of the outer action gives a correcting factor
in $V$ whose product with $u_w$ implements the pinned target action. This
product still lies over $w$ in the specified extension. Transport along the
pinned dual comparison in `EndoscopicDescent.realize` gives the required
matrix action for the chosen splitting.

## Aligning the target while keeping the source fixed

Let $A$ be the ambient pinned dual torus in $U$. The sum of the positive
coroots is regular and fixed by every pinned automorphism. Indeed, its
pairing with every root is nonzero, and an automorphism preserving the base
permutes the positive coroots. The proof `regularFixed` identifies the
induced map on cocharacters using the torus-compatible root datum
equivalence. Write $Z$ for the matrix image of this cocharacter. Both $c$
and every $u_w$ centralize $Z$ pointwise. Hence $Z\subseteq V$.

Use `matrixDominant` on the **target** realization with this cocharacter
and the lifts $(u_w,w)$. The resulting closed representation still has
image $V$. Its pinned torus $B$ contains $Z$, and the cocharacter is now
represented by a Galois-fixed dominant weight. By `DualDominant.action`,
the new pinned lifts $g_w$ also centralize $Z$ pointwise.

Regularity gives $C_U(Z)=A$ and maximality gives $C_V(B)=B$.
Since $B$ is abelian and contains $Z$, it lies in $A$. Hence $A$ centralizes
$B$, and the same two centralizer bounds give

$$
B=A\cap V,\qquad A=C_U(B).
$$

These are the equalities used from `MatrixAlignment`. The endoscopic
matrix is exactly $c$, so its action on $A$ is the one prescribed in
`alignedNorm`, with the inverse pinned twist in the dual action convention.
In `normAtOne` this gives a `MatrixNorm` with conjugating point $x=1$ and
torus coordinate $s=1$.

## The strict square

The ratio $g_w^{-1}u_w$ lies over the identity, hence belongs to $V$, and
centralizes $Z$. It therefore belongs to $A$. As $A$ is abelian, $u_w$ and
$g_w$ act identically by conjugation on $A$, in particular on $B$. Thus
one matrix implements both torus actions. `MatrixWeyl.restrict_action`
translates this into an equality on characters for the norm pullback $N^*$.
Density allows a simultaneous choice of $w$ matching both star actions
of any Galois element $\sigma$ (`MatrixWeyl.approximate`). We obtain

$$
\sigma_G^* (N^*\chi)=N^*(\sigma_H^*\chi)
$$

for every target character $\chi$, with both stars denoting the pinned
actions and with identity Weyl correction.

It remains to identify the pinned actions with coefficient conjugation on
the embedded tori. On the source, the identity is a valid correction by
`Source.Pinned`. The comparison `correction_central` shows that the
correction supplied by `starCorrection` is central, so its conjugation
disappears. On the target, rationality of the splitting makes the base
Galois-stable. The star and ordinary root datum actions agree.
`StarCorrection.character` with Weyl element one shows that the difference
of the two torus maps acts trivially on every character. Characters separate
maps into the split torus. The inclusion square `StarCorrection.square`
then shows that the correcting inner automorphism fixes the target torus
pointwise. `cancelOnTorus` cancels this conjugation on points.

Finally `latticeNorm` identifies $N^*$ with pullback by the actual torus
map $\xi$. Applying `StarNorm.sections` to the character equality with the
identity torus isomorphism gives $\xi(\sigma_G^*t)=\sigma_H^*\xi(t)$ on
points. Taking `starTorusPoint` of the source coordinate $t$ as the common
coordinate proves both equations in `Target.Strict`. This step uses the
pinning correction in `Source.Pinned` and needs no choice of its marked
rational origin.
