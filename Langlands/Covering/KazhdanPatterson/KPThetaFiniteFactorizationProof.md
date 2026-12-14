# Finite tensor factorization of the exceptional representation

`kpThetaFiniteFactorization` proves `KPThetaFiniteFactorizationStatement`,
the finite-place assertion of [Kazhdan and Patterson, *Metaplectic forms*,
Theorem II.2.1, p. 118](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
For every family of local realizations and reference vectors in the statement,
there is a nonzero equivariant map from the restricted tensor product of the
local longest-intertwiner images to the residue span. The ranges of all such
maps span the residue space under right translation by the finite adelic factors.

The proof applies `kpThetaFiniteFactorizationFromLocal` to two results.
`kpThetaFiniteComponent` gives isotypy of the smooth residue span at each
finite place. `kpThetaFiniteLocalTypeStatement` gives irreducibility and
scalar endomorphisms of each local image. It also shows that the lifted level
has fixed space of dimension at most one at almost every finite place.
Consequently, outside a finite set the prescribed nonzero fixed vectors
span those fixed spaces.

The reduction uses the finite level of each section to obtain invariance
of its residue under the lifted levels outside a finite set. This lets the
single-place spanning results combine into a spanning family of maps from
the restricted tensor product. Single-place isotypy at any one finite place
gives a nonzero residue vector, so at least one of these maps is nonzero.
