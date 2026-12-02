# Square integrability of the factors of a two-place character identity

The argument uses Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques*, §B.1.c and §B.1.f, printed pp. 79 and 81.
The finite product identity from the trace comparison tests the split
characters on the elliptic locus. For generic representations the
elliptic nonvanishing criterion then gives essential square integrability.

`hasTwoPlaceCharacterIdentity_of_generic_finite_family` starts from an
identity between the product of two generic split characters and a finite
sum of products of finite-dimensional division characters. Both split
factors have unitary central character, and the division factors are
irreducible at each index. The sum has positive natural multiplicities
and contains a prescribed term with trivial auxiliary factor.

At each division place the proof intersects the finitely many open
kernels and chooses a regular element in the intersection. Each such
element has a matching split regular elliptic element. The division
characters at the chosen elements are the dimensions of the
representations, as follows from the trace formula for finite-dimensional
smooth actions. The distinguished term gives a positive contribution to
the sum of natural numbers. The product identity forces both split
character values to be nonzero.

The proof regards the two characteristic-zero local fields as extensions
of their respective p-adic base fields with their original topologies.
It applies `padicGenericEllipticCharacterVanishing` at each place to get
essential square integrability and removes the real twist with
`isSquareIntegrable_of_essential_of_unitaryCentralCharacter`. Finally it
applies `hasTwoPlaceCharacterIdentity_of_finite_family` to group the
division terms by the classes of the two local factors.
