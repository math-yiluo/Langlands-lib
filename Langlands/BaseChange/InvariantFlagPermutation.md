# Reordering dimensions in invariant flags

Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, V 7–8 (printed pp. 872–873), uses
finite parabolic counts that are invariant under reordering block sizes.
The relevant flags are preserved by a fixed endomorphism and have
successive quotient dimensions given by the ordered block sizes.

`invariantFlagPermutation` constructs a bijection of invariant flags
for any permutation of the successive dimensions. In an adjacent swap,
the bijection of invariant intermediate subspaces in the intervening
quotient exchanges the two dimensions while fixing the other steps.
An induction on permutations of lists composes these bijections.
Over a finite field, the bijection gives equality of the corresponding
flag counts.
