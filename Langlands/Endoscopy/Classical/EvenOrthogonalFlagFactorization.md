# One split torus for all even orthogonal flags

Fix a field of characteristic zero and a square root `z` of the nonzero
discriminant of the binary plane. The module derives a common chart for the
flag cocharacters of `EvenOrthogonalRationalFlags`, used in the split even
special orthogonal case of AGIKMS §§1.1–1.2 and Appendix C.1.

`wingWeight z s` is the cocharacter of the split torus in the basis determined
by `z` whose composite with the torus embedding is `flagHom s`. This identity
is `wingWeight_spec`, and `wing_factor` packages it as an existence result.
The construction works also when the common chain has length zero.

`wingReindex z s` preserves the order of the coordinates except when the flag
chooses the other completion. In that case it swaps the two middle indices.
Indeed `wingBasis_neg` computes the effect of changing the sign of the square
root by multiplying on the right by the swap matrix. If there is no completion,
the basis change can mix the two middle coordinates, but both have weight zero.
In all cases `wing_transition` shows that nonzero entries of the transition
matrix connect equal weights after reindexing. The reindexing commutes with
reversal, so the reindexed negative block labels are still self-dual.

`Frame.eq_of_transition` proves equality as group scheme morphisms. Over any
test scheme, scalar extension of the transition matrix intertwines the two
diagonal matrices of powers of a unit, entry by entry. Conjugating back gives
equality in the defining representation, whose embedding is a monomorphism.
