# The Artin character of a CM subproduct

Let $K$ be totally real and take the CM family $F$ of the negative determinant
rows of a shape. For a subset $J$ of all rows, `Family.partialDiscriminant`
is $d_J=\prod_{i\in J}a_i$, with $a_i$ the `rowRad` from
`ProductCMDiscriminant`. Thus a positive row contributes $1$.

## Matching the character

By `aut_pair`, the automorphisms of each auxiliary quadratic extension
are the identity and CM conjugation. The latter cannot fix the chosen root,
since `Radical.anti` says the conjugation ratio is $-1$. This proves
`AuxiliaryField.fixes_radical_iff`. The Artin formula `quadraticSymbol_artin`
from `ProductQuadraticSymbol` therefore gives exactly the two values in
`AuxiliaryField.determinant_apply`. In particular the quadratic character
of the row radicand equals the assigned determinant. A positive row gives
the trivial character on both sides.

Bimultiplicativity now yields `Family.partial_character`, namely

$$
 \chi_{d_J}(x)=\prod_{i\in J}\operatorname{rowDet}_i(x).
$$

Taking all rows gives `Family.productDet_eq_character`. At a finite place
`Family.coordinates_character` multiplies the identities in
`Family.coordinates_spec`. The product over all rows and their individual
coordinates equals the finite component of the discriminant character,
for every choice of the local pairs and symplectic Satake values.
`quadraticSymbol_finite` evaluates this component by the local Hilbert
pairing. These identifications supply the character comparison in the
marked datum. They do not prove membership of the parameters in the
endoscopic images.

## Distinguishing the subproducts

`Family.partial_unramified` identifies the ramified places of $\chi_{d_J}$
with the union of the ramification sets of the negative rows in $J$.
At a place where one such row ramifies, all other factors are trivial on
integral units by disjointness. Thus ramification cannot cancel. In
particular the distinguished prime of a negative row detects membership
of the row in $J$ (`Family.partial_detect`).

By `quadraticCharacter_eq_iff`, equal square classes give equal characters,
so they select the same negative rows. Conversely when two subsets select
the same negative rows, intersecting the subsets removes only factors
$1$ from each product. This proves `Family.partial_eq_iff`, including the
empty subproduct and arbitrary positive rows.
