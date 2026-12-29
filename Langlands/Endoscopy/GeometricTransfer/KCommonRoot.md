# The common moving determinant on a real K-space

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 (p. 35), the matching sum has the factor $d(\theta^*)^{1/2}$. It uses the absolute determinant of $1-\theta^*$ on the quotient of the pinned torus Lie algebra by its fixed space. This module compares that factor across the norm data used for the components of a real K-space, as needed when combining the equations in I.4.11(ii) (pp. 95–96).

`PinnedDet.weight` computes the weight map of based transport. The pinned automorphism in a norm chart differs from the twist by an inner automorphism. Its action on the torus gives a root datum automorphism that preserves the base, so uniqueness of based transport identifies the action on characters with pullback by the inverse torus automorphism.

`PinnedDet.intertwine` takes an isomorphism relating two twists up to an inner discrepancy. Functoriality and inner invariance of based transport give a commuting square on characters. Characters distinguish maps into a split torus, so the torus isomorphism obtained from based transport intertwines the two pinned automorphisms. Differentiation and invariance of the moving determinant under linear equivalence give `PinnedDet.equal`.

`k_det` applies this calculation to the comparison and shift point of the real K-space and uses injectivity of the map to the algebraic closure to descend the equality. It allows different target groups. `KDiagram.commonRoot` takes the positive square root in a chosen component and endoscopic index as a complex unit. By `commonRoot_eq` it gives the determinant root for every regular row and column.
