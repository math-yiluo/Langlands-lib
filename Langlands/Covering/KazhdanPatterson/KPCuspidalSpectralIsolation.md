# Removing the outside and infinite-place variables

`KPHeckeSpectralComparison.hasSum` proves the character separation step
motivated by Mezo II, §13, in the proof of Theorem 13.1 (iii). It works
with the abstract comparison and assumes that each positive-side index
has a detecting test on which its coefficient has positive real part and
all the other positive-side coefficients have nonnegative real part.

For fixed finite and infinite tests, the empty product gives summability.
`boundedCharacterSeparation` yields zero sum on the Hecke fibre of the
linear term. This fibre is the range of the left inclusion of `Option ι`.
Next `archimedeanUnitaryCharacterSeparation` with zero comparison scalar
gives zero coefficient sum on each unitary equivalence class there.
A class containing `some i` must contain `none`, since otherwise the real
part of its sum on the detecting test would be positive. Thus the class of
`none` contains every index. Dropping its singleton term gives the
unconditional sum of the remaining coefficients with value `-c f none`.

`exists_positive_product_test` supplies the tests for products of local
characters. At each place a compact open subgroup fixes a nonzero vector
of the chosen irreducible representation. The character on the unit of
its Hecke corner equals the dimension of the fixed vectors, by the corner
trace formula. Products are therefore natural numbers, positive for the
chosen tuple. This includes the empty product.
