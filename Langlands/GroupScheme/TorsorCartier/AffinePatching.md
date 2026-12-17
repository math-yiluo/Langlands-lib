# Beauville–Laszlo patching of flat affine schemes

Let $U,D$ be the two pieces of a Cartier patch over $S$ with overlap $K$.
The construction `overBase` composes a scheme's structural map to its piece
with the map of the piece to $S$. It allows the gluing argument to take
place in the category of schemes over $S$. The open piece is affine over
$S$ by `affine_open`, the neighbourhood is affine by hypothesis, and the
overlap is affine by base change and composition.

## Objects

`affineObjects` proves `AffineObjects i j` from `IsCartierPatch I i j`.
For flat affine $P/U,Q/D$ with a specified common pullback $W/K$, form the
gluing $X/S$ using `exists_gluing` from `AffinePatching.Glue`. This gives
an affine scheme whose coordinate rings are the rings of matching pairs.
Pasting each pullback square with the overlap square identifies $W$ with
both $P\times_S D$ and $Q\times_S U$.

On each affine open in `covers_localPatch`, the coordinate rings thus
satisfy the pushout hypotheses of `BeauvilleLaszlo.Patch.flat`, by
`isPushout_comap`. Flatness over the pieces gives the required flat ring
maps on the same charts. The algebraic conclusion gives flatness of $X$
and the two base change identities locally. `flat_of_local` and
`isPullback_of_local` prove them globally. Commutation on $W$ follows
from the gluing property.

## Arrows

`affineArrows` proves `AffineArrows i j` for the same patch. For a flat
affine $X/S$ and its given restrictions $P,Q,W$, pasting gives the
pullback description of $W$ over $X$ and $K$. On the same affine cover
all three coordinate rings are therefore extensions by the flat algebra
of $X$. By `BeauvilleLaszlo.Patch.pullback_flat`, the ring of $X$ is the
pullback of those of $P,Q$ over that of $W$. The lemma `isGluing_of_local`
yields the gluing condition over $S$. Its universal property `IsGluing.desc`
then gives existence and uniqueness for compatible maps to any affine
$Y/S$. Passing to underlying scheme morphisms preserves the specified
commutation equations and uniqueness.

These are internal results for patching torsors. The schemes being glued
need no finiteness hypotheses, and $D\to S$ need not be flat.
