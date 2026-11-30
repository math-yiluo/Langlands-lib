# The cuspidal cover of simple types over a fixed character

`Langlands.BushnellKutzko.simpleTypesOverCharacterCover` proves the existence,
equivalence compatibility and coverage clauses of
`SimpleTypesOverCharacterCoverStatement`.

The proof fixes a Heisenberg representation over the given simple character
and a β-extension. A family of residue bases of the relative lattice-chain
layers identifies the quotient by `J¹` with a product of general linear
groups of the same rank. The map sends an irreducible cuspidal input to the
tensor product of the chosen β-extension with its inflated homogeneous tensor
power. The finite-coordinate model of the input provides the witnesses in
the simple type predicate. The action is trivial on `J¹` in the inflated
factor, which gives smoothness of that factor. Tensoring the input equivalence
in each layer proves compatibility with equivalences.

For coverage, uniqueness of the Heisenberg representation identifies the two
restrictions of the β-extensions. Their difference is a character trivial on
`J¹` and given on the relative units by a residue determinant. The quotient
calculation identifies it with the product of the same determinant character
over the layers. Changing the layer bases conjugates the matrix actions in
each layer. The resulting equivalence of inflated factors on the relative
units extends to `J`, since those units and `J¹` generate `J` and both factors
kill `J¹`. Tensor balancing and multilinearity put the difference character
into a determinant twist of the single cuspidal input. The twist preserves
irreducibility and acts trivially on each unipotent radical used to test
cuspidality. Finite-coordinate equivalences and carrier lifts give the
equivalences on the independent carrier universes in the statement.

The quotient and construction follow Bushnell–Kutzko, *Simple types in GL(N):
computing conjugacy classes* (1994), (3.1)–(3.3), printed pp. 123–124. Coverage
is the surjectivity assertion in (3.6), printed p. 125. Literature ID
`bushnell-kutzko-1994-simple-types-conjugacy-classes`, SHA-256
`fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`.

The Heisenberg uniqueness and β-extension comparison are from
Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), (5.1.1) and (5.2.2), printed pp. 158 and 166. Literature ID
`bushnell-kutzko-1993-admissible-dual`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
