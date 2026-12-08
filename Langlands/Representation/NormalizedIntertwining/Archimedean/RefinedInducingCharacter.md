# Inducing characters and unipotent radicals in stages

`inducingCharacter_flatten` factors the character for a flattened block shape
into the character for the coarse shape and the characters for the parabolics
inside its blocks. A flattened half-modulus exponent is the sum of its outer
and inner exponents. The proof calculates this using the starting matrix
coordinate of the corresponding block. Multiplicativity of the determinant
for a block-diagonal matrix and the laws of complex powers of positive reals
then give the character identity. `slice_flatten` substitutes this identity
and the nested Levi embedding into the definition of a slice.

The radical lemmas use `Parabolic.flattenedUnipotentComparison` and the
Levi decomposition of the coarse parabolic. They show that the coarse
radical lies in the flattened radical and express an element of the
flattened radical as a coarse unipotent times block-diagonal inner
unipotents.

These are identities for the normalized induction in stages used in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.11, p. 641.
