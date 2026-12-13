# Commutativity of Cartan subgroups in a connected group

Let $G$ be a topologically connected linear real reductive group, $\mathfrak h$ a Cartan subalgebra and $H$ its Cartan subgroup in the norm-one group. The theorem `commute_of_mem_cartanSubgroup_of_connected` proves that any two elements of $H$ commute. `cartanSubgroupCommGroupOfConnected` equips $H$ with the resulting commutative group structure, keeping its subgroup operations. In particular this supplies the commutativity needed for Weyl integration on each Cartan of a connected group.

## Proof

The proof adapts the polynomial argument of `RegularAmbientCommutant` and the perturbation argument of `CartanRegularCurve` to the assumption `ConnectedSpace G`.

For regular $g$, the fixed Lie algebra is a Cartan subalgebra by `isCartanSubalgebra_fixedSubalgebra_of_innerType`, since connectedness implies inner type. The rank coefficient and trailing degree results of `WeylDiscriminantRank` and `InnerTypeRegularCartanProof` imply that `adjointFixedSpaceMap` acts by a nonzero scalar on that fixed algebra. Its image therefore contains the fixed algebra.

The joint commutator tests commutation in the ambient associative algebra both with the image of this polynomial map and with $g$. Its kernel lies in the commutant of the fixed algebra. If this inclusion were strict, a maximal nonzero minor at $g$ would vanish on small exponentials of Lie algebra elements near a regular direction of the fixed Cartan. Indeed, the nearby Engel subalgebras are conjugate, and their commutants lie in the corresponding joint kernels at sufficiently small nonzero times. The minor in Lean is expressed as a determinant using a right inverse and a projection. Analytic continuation first in the exponential parameter and then in the Lie algebra direction gives vanishing on all exponentials. An analytic path from the identity to $g$ in the linear realization gives the contradiction. Thus every ambient element commuting with the fixed Lie algebra commutes with $g$.

For $x,y\in H$, choose a Lie regular direction $X$ in $\mathfrak h$ whose exponential stays in the norm-one group. The perturbation $xz$ with $z=\exp(tX)$ is regular for all sufficiently small nonzero $t$. The proof uses the pairwise disjoint kernels of the commuting adjoint differences transverse to the Cartan and the rank coefficient formula. The fixed Lie algebra of $xz$ is $\mathfrak h$. Hence $y$ commutes with $xz$ by the ambient result. Since $y$ fixes $X$, it commutes with $z$ as well, so cancellation proves $xy=yx$.
