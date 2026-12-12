# Relative roots of an adjoint unramified group

The theorem `adjointRelativeRootLattice` proves `AdjointRelativeRootLattice`.
The proof uses the restriction of absolute roots to relative roots from Borel and
Tits, *Groupes réductifs* (1965), §5.1, p. 95. It gives the integral generation
in the adjoint case used by Li, *Some results on the unramified principal
series of p-adic groups* (1992), p. 752.

After passing to a splitting field of the Borel's maximal torus, the group is
still adjoint, and the roots of its split root datum span the integral character
lattice. Restriction onto the character lattice of the smaller split torus is
surjective. Its characters descend uniquely from the splitting field, and the
absolute roots restrict to relative roots. Up to sign, each relative root lies
in the Borel. The root model identifies its coordinate functional with one of
the specified roots or a half of a multipliable-kind root. The inverse image of
the subgroup they generate contains the entire absolute root lattice, so
surjectivity gives the claimed equality.
