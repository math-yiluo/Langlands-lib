# The identity permutation

The empty inversion set of the identity permutation makes both products in
the normalizing factor equal to one. This is the identity case of the
normalization in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l’École Normale Supérieure 22 (1989), §I.1.

`inducedIdentity` expresses the identity intertwiner with the codomain of a
permutation known to be the identity. `normalized_num_of_eq_one` shows
that every normalized presentation of that permutation has numerator
equal to its denominator times this map at each parameter. The dominance
condition for the unnormalized integral is vacuous. The proof uses
`intertwiningIntegral_one` for the unnormalized value and cancels its
nonzero denominator in the normalization equation.
