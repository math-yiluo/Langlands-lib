# Recognizing a fixed Levi center by its cocharacters

The split centers in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.1.7(1), pp. 10–11 and II.4.4–8, pp. 303–309
are represented in `CutTori` by a basis of the lattice of restrictions.
This module derives a converse from integral torus duality. It applies to
a given geometric inclusion and a given coordinate system on its source.

## Criterion

Fix the action $\sigma$ on the absolute datum, a set $M$ of Levi roots,
a frame $e$, and a character identification $r$ with a split torus $A$.
Let $j:C.T\to A$ be a group scheme morphism from a split torus with
coordinates indexed by $I$. Then `existsUnique_centerMap_iff` identifies
the existence of a unique basis $b$ with $j=\mathrm{centerMap}(e,b,C,r)$
with the conjunction of two conditions.

* `FixedSubtorus` means that $j$ is a closed immersion, that the roots in
  $M$ restrict trivially, and that restriction is unchanged by $\sigma$.
* `HasDirections` means that every integral cocharacter fixed by $\sigma$
  and killing $M$ lifts through $j$. The equality is expressed by the
  lattice pairing on every absolute character in the coordinates $r$.

No finiteness of the acting group is required. The criterion concerns the
specified action on characters and does not assert descent of a torus.

## Proof

Write $R(x)$ for the coordinates of $j^*(r(x))$ (`torusRestriction`).
Each component of $R$ is a fixed integral functional vanishing on $M$,
so `Direction.point_mem` puts its real point on the fixed Levi flat.
Pairing with this point shows that $R$ vanishes on the kernel of
restriction to that flat. Consequently $R$ descends to a map from the
image lattice to $\mathbb Z^I$. A closed subgroup of a split torus has
surjective restriction on characters, giving surjectivity of this map.

Conversely, if a character restricts nontrivially to the flat, one of its
coordinates in a finite integral basis of the image lattice is nonzero.
This coordinate is itself a fixed integral functional killing $M$.
`HasDirections` lifts it to a cocharacter of $C.T$, so the original
character restricts nontrivially along $j$ (`HasDirections.detects`).
Thus the descended map is an isomorphism. `FixedSubtorus.centerBasis`
uses it as the coordinate map of a basis. The proof only needs the kernel
implication in `detects` for this construction. Equality of morphisms
follows by testing all characters. Equality of their restrictions recovers
all the basis coordinates and hence the basis itself.

For the reverse implication, `centerMap` is closed and kills the specified
roots by `CutTori`. Pairing with vectors of the fixed flat gives invariance.
Every fixed integral functional killing $M$ vanishes on the kernel of the
surjective character pullback by `centerMap`. The descended functional on
$X^*(C.T)$ is represented by an actual cocharacter by perfectness of the
split-torus pairing, proving `centerMap_hasDirections`.
