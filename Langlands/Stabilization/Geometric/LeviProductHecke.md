# Hecke conditions for single-place products

In Arthur, *A stable trace formula III*, §3, pp. 39–41, the products in
(3.10)–(3.12′) are used as tests on the central height domain of a global
Levi. This module gives sufficient local conditions for the Hecke space
of `GeometricTests.hecke`, using its chosen compact group at infinity.

`SmoothFactor` asks for local constancy at a finite place. At an infinite
place it asks for a smooth function of finitely many complex matrix
entries locally on each component, allowing left translation of the
origin of each entry. `HeckeFactor` adds the inverse local central
character law and, at infinity, a finite-dimensional bound for the
left and right translates on the local component under the projection
of the chosen compact group. These are conditions on a local function,
separate from its support bounds.

The coordinate projection from each component of the height domain is
continuous, so local equalities near a point pull back to local equalities.
This proves `HeckeFactor.smooth_pull`. For `HeckeFactor.finite_pull`,
the archimedean translate space pulls back by a linear map. At a finite
place the compact group at infinity projects to the identity, and the
span of the function itself suffices. `ArchCompact.finiteType_iff`
translates this into the compact type condition of the Hecke space.

`SmoothOnDomain.mul` takes the disjoint union of two lists of matrix
entries and multiplies their smooth functions. `ArchCompact.FiniteType.mul`
uses the product of two finitely generated submodules of functions of the
compact variables. Induction gives both properties for finite products.
The local character laws multiply to the inverse of the character on
$V$. Together with `LeviProductBounds.compactSupport` this proves
`LeviProductBounds.mem_hecke`.

`LeviProductBounds.heightDomainProducts` uses the result when the
distinguished factor belongs to the specified compact subspace. The
regularity assumptions at that place are confined to this subspace.
The support bounds still apply to all factors, and the compact
replacement property `HeightDomainCut` is an input. This construction
also takes the local orbital maps and cuspidal subspaces as data.
