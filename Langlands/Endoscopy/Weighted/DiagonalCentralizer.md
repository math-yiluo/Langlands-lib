# Full centralizer at an intermediate field

Let $F\subseteq E\subseteq K$ be a tower of fields and $G$ a group scheme
over $F$. The homomorphism `GeometricLie.towerPoint` reads a rational
point of $G_E$ as a $K$-point of $G$ by forgetting the base change and
extending its coefficients. Under the Lie base change equivalence,
`towerPoint_smul` identifies the adjoint action on vectors extended from
$F$ with the action of this point. This follows by naturality of base
change and the adjoint action.

In `LocalLevi.Diagonalizes.centralizer`, take $G$ to be the Levi and $K$
the separable closure. Suppose a point over $E$ diagonalizes a rational
vector geometrically at a regular toral parameter. Then the pinned torus
over $E$ represents the entire scheme centralizer of the diagonalized
vector over $E$.

The regular chart gives a maximal torus representing the original
centralizer. This property survives extension to $E$ and conjugation, the
latter by transport across the inner automorphism. The diagonalization
and `towerPoint_smul` put the new vector in the image of the pinned
torus differential over $K$. The lemma
`ToralCentralizer.represented_of_extended_tangent` descends this image
membership by faithful flatness, using the natural scalar extension
isomorphism for the Lie algebra. Thus the pinned torus centralizes the
vector already over $E$. Its inclusion factors through the representing
torus, and maximality makes the factor an isomorphism.
