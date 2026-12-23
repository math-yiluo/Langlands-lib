# Compatible normalizations at two finite places

In *A stable trace formula III*, §8, pp. 121–123, the identification of
local and global Galois groups is used in comparing the torus quotients
in (8.7). Lemma 8.1 on p. 118 also requires dependence on the isomorphism
class of the local data. The following auxiliary statement concerns the
arithmetic of such identifications in a comparison using norm groups.

Let $E/F$ be a Galois extension of number fields. Let $P,Q$ be two finite
places with a unique prolongation to $E$, each supplied with coordinates
from the same Galois module $M$ to the multiplicative group of the upper
completion. `FullPlace.Matches` asks for a commutative square of field
isomorphisms between the two local extensions. The base isomorphism must
respect the rational $p$-adic field (`FullPlace.OverPadic`), allowing the
two residue primes to agree by an equality. Conjugation must intertwine
the two decomposition maps into $\operatorname{Gal}(E/F)$, and the upper
isomorphism must identify the two systems of multiplicative coordinates.

For a family of local invariants satisfying `RelativeClassFormation` at
every prime, `FullPlaceConjugacyStatement` asserts that any class in
$H^2(\operatorname{Gal}(E/F),M)$ is normalized at $P$ if and only if it
is normalized at $Q$, provided they match. This is the consequence of
invariance of the relative invariant under conjugacy and preservation of
the degree of the local extension. The statement assumes the compatible
square and makes no assertion of the existence of global data or of (8.7).
