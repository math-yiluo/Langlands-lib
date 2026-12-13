# Iwahori factorization along a finite permutation

An integral upper unipotent matrix factors over the valuation integer ring
into the upper subgroups for the entries inverted and preserved by a
permutation. The inverted entries occur in the left factor, using inversion
to reverse the order in the upper unipotent factorization. The factors are
unique. A mirror-compatible permutation commutes with the unitary twist
on the factors, so the two factors of a unitary upper unipotent element are
unitary and lift to the similitude group with multiplier one.
`finiteIwahori_decomp` applies this factorization to the upper factor in the
Iwahori decomposition. The remaining upper factor has zeros at inversions.
The diagonal and the strict lower factors also retain the required entry
bounds under permutation conjugation. Thus the product of those three
factors is the right complement.

`finiteIwahoriReflection_mem` reduces the rank-one relations to the two-cell
calculation and to a single choice of conjugation for all the inverted upper
entries. Each such entry has integral order at least zero. Right
multiplication of the monomial by the reflection transports the required
order along the reflection permutation.
