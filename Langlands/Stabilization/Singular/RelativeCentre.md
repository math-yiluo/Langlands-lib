# The elliptic Kottwitz group of a reductive centralizer

Let $F$ be a number field, $K$ its algebraic closure, and $\Gamma=\operatorname{Gal}(K/F)$. For a morphism $i:I\to G$ of connected reductive groups, put $p=\pi_1(i)$, a map of integral Galois modules. The intended case is the inclusion of a connected semisimple-element centralizer of full rank. The definitions make sense for every $i$. The interpretation as a quotient by the ambient dual centre uses surjectivity of $p$.

The source is R. Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §4.6, p. 379, §6.5, p. 382 and §9.6, p. 395. The character description uses Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §§1.5–1.8, pp. 615–617. For a surjection $p$ the sequence of diagonalizable groups dual to
$$
0\longrightarrow \ker p\longrightarrow \pi_1(I)\xrightarrow{p}\pi_1(G)\longrightarrow 0
$$
identifies the group with character module `relativeCharacters` with $Z(\widehat I)/Z(\widehat G)$. The character modules may have torsion. `project` restricts complex characters to $\ker p$, and `fixedInclusion` precomposes with $p$. `IsElliptic` is the vanishing of $\operatorname{Hom}_\Gamma(\ker p,\mathbb Z)$, the cocharacter criterion used on p. 395.

In the elliptic case the fixed quotient has trivial identity component. The definition `kottwitzGroup` uses its fixed points directly. It requires a geometric lift and a lift fixed by each finite and real decomposition group, using `PlaceEmbeddings.standard`. The geometric lift gives the condition at complex places. A fixed lift $t$ over a completion makes the local connecting cocycle zero. Conversely, if the local class vanishes, subtracting a local cobounding element from a geometric lift gives a locally fixed lift. Thus the lifting condition expresses the local triviality in §4.6. `fixedProjection` uses the same global fixed lift at every place.

`HasBoundary` writes the connecting map as a relation. It uses a geometric lift $t\in Z(\widehat I)$ in additive character coordinates and a continuous cocycle $z$ in $Z(\widehat G)$ representing the specified class of `DualCentreSha`. For every $\sigma$ it requires $i^\vee z(\sigma)=\sigma t-t$. This sign agrees with the differential in `ProfiniteCohomology`. This module defines the objects and maps. It makes no assertion about their exactness or the existence of an inner twisting.
