# The determinant on the opposite radical

Let \(i:S\to G\) be a map from a split torus and let \(M\) represent
the centralizer of the cocharacter induced by \(\xi\) of \(S\).
This construction gives the sign test needed for `ChamberSystem.positive`
inside a wall Levi, here denoted by \(G\).

`WallDeterminant.character` is the determinant character of the action
of \(M\) on the Lie algebra of a represented dynamic radical for \(-\xi\).
The centralizers for the two signs agree. When \(i\) factors through
\(s:S\to M\), `characterRestrict_centralizerAdjointDeterminant` identifies
its restriction along \(s\) with `positiveWeightCharacter i (-ξ)`.
This sums the weights pairing negatively with \(\xi\), each with its
Lie weight space dimension.

Over a nonarchimedean local field, `HasChamberLieLattice.exists_wallCharacter`
constructs such a character for an affine \(G\) locally of finite type and
affine \(M\), using affine representability of the opposite radical.
Suppose \(K\) admits the stated split, stable Lie lattice and
\(u\,l(m)\,w\in K\), where \(l:M\to G\) is the inclusion and \(u,w\)
belong to the dynamic radicals for \(\xi,-\xi\) respectively.
Then the logarithmic height of \(m\) on this character is nonpositive.

Indeed the tangent image of the opposite radical is the negative
weight summand. Its complement is the tangent submodule of the
parabolic for \(\xi\), by the dynamic Lie description and the internal
weight decomposition. The lattice splits along these summands by its
hypothesis at \(-\xi\). Conjugation by \(u\) preserves the complement,
and conjugation by \(w\) preserves the negative summand. Both adjoint
operators differ from the identity by nilpotent operators by
`Dynamic.isNilpotent_adjoint_sub_one_of_mem_unipotent`. On the negative
summand the middle operator acts by the differential defining the
character. The product preserves the lattice, so `LatticeRetraction.det_of_split`
puts the determinant of that differential in the valuation ring.
The affine evaluation formula for the determinant character and
`exp_localHeight` give the asserted inequality.
