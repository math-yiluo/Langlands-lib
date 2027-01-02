# Classifying open framings by local Grassmannians

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §4.15, p. 84, uses a homomorphism from a product of local
Picard groups to the global Picard stack. This auxiliary construction
keeps a section of the global torsor on the complement of the marked
points. It describes the resulting groupoid for a fixed test algebra.

Let $X$ be smooth of relative dimension one and separated over a perfect
field $k$. Let $s$ be a finite set of closed points with coordinates for
`FamilyDisc`, and $R$ a commutative $k$-algebra. Write $U$ for the
complement over $R$. For each $x\in s$, `DiscCoordinates` supplies
isomorphisms over $X_R$ from the ordinary disc and puncture for $R$ to
the corresponding objects of the patching diagram. These isomorphisms
must commute with the puncture inclusions.

Suppose $G$ is an affine flat locally finitely presented group scheme over
$X_R$, and for each $x$ identify its restriction to the ordinary disc
with the base change of an affine group scheme $H_x$ over $k[[z]]$.
`DiscCoordinates.equivalence` identifies the groupoid of $G$-torsors
with section over $U$ with the discrete category on
$\prod_{x\in s}\operatorname{Gr}_{H_x}(R)$. Here the Grassmannian
uses torsors with section over the puncture.

`frameArrowEquivalence` converts the section into an equivariant map
from a fixed trivialized torsor on the open. It uses `openFrameEquiv`
on objects and its naturality on arrows. Apply `indexedTorsorGluing`
and `DiscFrames.frameClassifier` to separate the modifications at the
marked points. `factors` combines the equivalences `modificationClasses`
for those modifications.

`equivalence_obj` identifies the resulting function with `classes`.
The latter pulls the torsor directly to each ordinary disc and reads
the frame along the map from its puncture to $U$. The proof compares
indexed and direct restriction via `torsorDisc` and then uses
`modificationClasses_direct`. The counit gives `classes_surjective`,
and fullness and discreteness give `classes_eq_iff`. The construction
assumes the coordinate and group comparisons. It does not assert
compatibility across test algebras or with multiplication.
