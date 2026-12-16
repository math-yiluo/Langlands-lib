# Ordered torus coordinates for the real even orthogonal parameter

`Langlands.Endoscopy.Real.realTorus` proves [`RealTorusStatement`](RealTorusStatement.md). Assume the standard parameter satisfies the real `IsL` condition and comes with a multiplicity-free decomposition into irreducible orthogonal blocks satisfying `HasRealLines`. In dimension $2(m+1)$ there is a unique tuple $k_1>\cdots>k_m>0$ for which special orthogonal conjugation gives the prescribed pair actions with indices $(k_1,\ldots,k_m,0)$. Uniqueness concerns the tuple alone.

This normal form is a derived calculation for the stable parameter classes in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The choice of chamber and the powers of $z/\bar z$ relate the calculation to Kaletha–Mezo, §5.2, Lemma 5.2.2 and its proof on p. 34 (`kaletha-mezo-2605-06922-v1-pdf`, SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`). The calculation concerns the standard representation and makes no identification of a Tits lift or packet.

## Constructing the basis

`card_planes` counts the planes as the complement of the two distinct line indices among the $m+2$ blocks. By [`realPlane`](RealPlaneProof.md) and `RealPlaneStatement.weights`, each plane has a positive index $u$ and an equivalence with the model induced from $(z/\bar z)^u$. Distinct planes have distinct indices. In `order_planes` we pull back the reverse order on the natural numbers along this injection. The increasing enumeration `monoEquivOfFin` for that order gives the planes in strictly decreasing order of index.

`assemble_pairs` starts in the block coordinates `D.coord`. Each enumerated plane contributes its two model coordinates. For the trivial and sign lines with entries $a,b$, the final pair is
$$
(a+b,\ a-b).
$$
The complex subgroup fixes both entries and the lift $j$ negates $b$, exchanging the two coordinates. `line_pair` checks the action for every Weil element using the two forms $z$ and $zj$. This also handles $m=0$, when the final pair is the whole space.

The resulting linear map is injective. The plane equivalences recover every plane, and half the sum and half the difference of the final coordinates recover both lines. The equivalence `torusPairs` gives equality of source and target dimensions, so the linear map is an equivalence. Block equivariance and the component calculations give `IsWeightBasis`. Finally `IsWeightBasis.specialize` corrects the invariant form and, if necessary, the determinant by the reflection on the zero pair. This gives the required conjugator in the special orthogonal group.

## Recovering the ordered indices

Take any other tuple $l$ with the stated properties. In `project_plane`, include a fixed plane in the original space via `D.coord.symm`, apply the new weight basis and project to each pair. These are intertwining maps. At least one is nonzero, since otherwise the basis would kill the image of a nonzero vector of the plane. Irreducibility of the source makes this map injective, and both spaces have dimension two, so it is an equivalence.

`plane_index_pos` rules out index zero. The zero model fixes $(1,1)$, whose preimage would be a nonzero fixed vector. Its orbit spans only a line, whereas `FiniteIndexRestriction.span_orbit_eq_top` makes it span the irreducible plane.

For the plane at position $i$, uniqueness in `realPlane` now gives a position $f(i)$ with $l_{f(i)}=k_i$. Strict decrease of both tuples makes $f$ strictly increasing. By `StrictMono.eq_id` every strictly increasing self-map of the finite linear order `Fin m` is the identity. Hence $l=k$.
