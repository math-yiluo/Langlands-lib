# Proof of stability under an algebraic twist

`geometricSelection` proves `GeometricSelectionStatement`: the two-way stability of the discrete selection for the invariant labels of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, p. 1205. The algebraic twist acts on the adelic group through a group scheme automorphism.

## Realizing the equations

Naturality of the infinite projection and of each finite place projection proves stability of the away group under the automorphism and its inverse. On the infinite group the same scheme automorphism gives a continuous group isomorphism with continuous inverse. `MatrixRealization.contMDiff_toInfinite` gives smoothness in both directions, and `map_ofInfinite` verifies the lift identity. The continuous circle character restricts to a smooth character at infinity by applying `LinearLieGroup.finiteDimensionalUnitHomSmooth` to its map into the complex units.

The derivative of the inverse is bijective by the diffeomorphism theorem. `groupHomTangent_lie_of_separating` identifies it as a Lie homomorphism since smooth functions separate tangent vectors. Complexification and extension to the universal enveloping algebra give an algebra automorphism that restricts to the center. The infinite projection is a left inverse of the inclusion, so any other compatible lift is equal to this one. An endomorphism with the given generator action agrees on all Lie generators by tensor induction and hence on the entire enveloping algebra by the universal property. This gives the claimed equivalence of the infinitesimal tests.

## Reversing the selection argument

First consider covariance for $\theta$ itself. `IsSelectedIrreducible.map_twist_of_contMDiff` gives the forward implication. For the reverse implication, irreducibility passes back through the inverse unitary. Next, pull a nonzero smooth fixed vector back through the unitary. Covariance preserves the level condition, and smoothness follows by smooth intertwining and the equivalence of smooth vectors before and after a character twist.

To pull back a central eigenvalue equation, write its central argument as the image of some $z$ under the composite of the inverse-differential action and the character shift. This is possible because the first map restricts to a center automorphism and the shift has a right inverse given by the negative differential. The smooth-vector intertwining formula and the character-twist formula identify the two actions on the vector. Invariance identifies their eigenvalues, and injectivity of the unitary gives the desired equality. For the Hecke equation, push the transversal forward by $\theta$ and cancel the common nonzero character value and the unitary.

## The twisted point and the closed span

For the operator at $a\theta$, composing with $\rho(a^{-1})$ gives covariance for $\theta$. The extra factor preserves each invariant image subspace in both directions. Thus the original unitary and its inverse both take selected irreducibles to selected irreducibles. Equivariance of isotypic parts gives the membership equivalence. Finally `selectedSubspace_eq` presents the closed span as the closure of the sum of selected irreducibles, to which `twistImage_topologicalClosure_sSup` applies.
