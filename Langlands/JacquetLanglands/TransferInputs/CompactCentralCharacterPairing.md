# Character pairing on a compact central quotient

For two finite-dimensional smooth complex representations with the same unitary central
character, `exists_compactCentralCharacterPairing` proves that the product of the
conjugate first character and the second character descends to a function on the
compact central quotient. Its integral for an invariant probability measure is the
dimension of the space of intertwining maps. This is the compact-modulo-centre
Schur pairing used in Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales
simples p-adiques*, §A.3 and §B.1.f.

The proof intersects the open stabilizers of each finite basis to see that both
representation kernels are open. The product of their intersection with the centre
acts by the same unitary scalar on the two representations. The induced action on
the space of linear maps factors through the quotient by this open normal subgroup,
which is finite because it is a discrete quotient of the compact central quotient.

A positive power of any group element lies in this subgroup. The operator on the
first representation is thus annihilated by a separable polynomial of the form
`X ^ n - C a` with `‖a‖ = 1`. Its eigenvalues have norm one, so evaluating its
character at an inverse gives the conjugate character. The product on the central
quotient is consequently the character of the factored action on linear maps.
The invariant probability measure pushes to the uniform probability on the finite
group. Mathlib's finite character averaging identity computes the resulting sum as
the dimension of the invariant linear maps, which are precisely the intertwiners.
