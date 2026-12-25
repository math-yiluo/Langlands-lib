# Commutation and residual extraction

`initialMoves` proves `InitialMovesStatement` using the presentations of the inductions in `InitialMoves.Inputs`.

Suppose the interval $\Delta$ of length $y+1$ and the singleton $\Gamma$ were linked. Precedence of $\Gamma$ over $\Delta$ would force the center $-y/2$ of $\Delta$ to be at least the center $(1-d)/2$ of $\Gamma$ plus one (`HasCenter.not_precedes_of_lt`), which $d-1\le y$ excludes. In the other direction, the base of $\Gamma$ must be an integral shift $j>0$ of the base of $\Delta$. The two center equalities and injectivity of the scalar norm along twists, which is strictly antitone, give $j=y+(1-d)/2$. Thus $j\le y$, so the singleton lies in the interval, contradicting linkage. `adjacentUnlinkedSegmentSwap` gives an isomorphism of the GL products. Applying the common outer functor and composing the two identifications gives an equivalence of full inductions, which transports the original injection.

For the leading singleton, induction in stages gives a map to the induction from the chosen table parabolic. Irreducibility makes the injection nonzero. `InducedMap.residual` uses normalized Frobenius reciprocity and finite length to produce a simple $C$ embedded in the remaining inducing representation, with the external product of the singleton and $C$ a simple subquotient of the Jacquet module in product coordinates.

Table admissibility provides a label for $C$. Pull the actual Jordan–Hölder count back along the inverse Levi coordinates, cancel the two changes of coordinates on the constituent, and tensor the identity with the isomorphism from the table representative to $C$. The resulting count is positive by uniqueness of Jordan–Hölder multiplicity and `compositionMultiplicity_pos_iff_isSubquotient`. The same isomorphism transports the residual injection to the table representative. This gives both the lower bound by a basis vector and the required ordered embedding.

Finally, apply the inverse of the `JacquetRun` comparison to the basis vector at $p$ and evaluate at $A q$. Relabeling a basis vector and evaluating a relabeled sum give the asserted equality of individual coefficients.
