# Detecting maximal apartments by rank

For a chart $C$ realizing a transport $t$, `Chart.Realizes.maxApartment_iff` identifies `C.MaxApartment` with the inequality
$$\operatorname{splitRank}(C.G)\leq \operatorname{rank}_{\mathbb Z}(t.\mathrm{invariantDirections}).$$
This internal criterion combines the bound in `FacetGeometricSplitRank` with a converse by descent. It allows one transport to compare maximality over different fields.

For the converse, evaluate the character lattice on the invariant directions and take the image. Its rank is the rank of the directions by `InvariantTorus.rank_eval`. Identify this image with the character lattice of a split torus over the original field by choosing a finite index type in the field universe. The resulting lattice quotient is unchanged by every transport operator since each direction used in the evaluation is invariant.

After passage to the separable closure the quotient gives a closed immersion into the pinned torus. Compose with the chart torus inclusion. To check equivariance of this composite, write its action on points in chart coordinates using the base change equivalences. On these points each character evaluates as its image in the quotient. For a Galois element, choose the tame operator it realizes and apply the torus part of `Realizes`. Invariance of the quotient then gives equality on all characters, which separate split torus points.

`DiagramQuotientDescentProof.exists_hom_of_equivariant` descends the composite. Its closed immersion property descends by faithfully flat base change. The same formula on points gives the containment required by `MaxApartment`, and the assumed rank inequality makes this split torus maximal.
