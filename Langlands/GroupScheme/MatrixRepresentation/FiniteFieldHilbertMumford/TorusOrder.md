# The Laurent order on a split torus is the minimum active weight

Choose a character basis for the restriction of the representation to the
split torus. This choice depends on the representation of the torus.
The same basis works for every cocharacter and every vector.

On the Laurent test the \(j\)-th diagonal entry for a cocharacter \(\lambda\)
is \(T^{\langle \chi_j,\lambda\rangle}\), where \(\chi_j\) is the
character of the \(j\)-th basis vector. The orbit coordinate is this
monomial times the \(j\)-th coordinate of the vector. The constant
invertible basis change preserves Laurent order bounds. Thus, for a
nonzero vector, the order is the smallest pairing among its active
characters. This is the weight-support formula for the order at zero in
the rational Hilbert–Mumford argument.

`cocharacterOrbitVector_order_iff_of_characterBasis` states this for any
given basis \(b\) of character vectors of the restriction to the torus, with
characters \(\chi_j\). It needs no splitting hypothesis. The basis can thus be
chosen over a smaller field and transported. `exists_basis_cocharacterOrbitVector_order_iff`
is the special case for a split torus, with the character basis supplied by
`exists_characterBasis`.
