# Exponential tests and permutation orbits

For real shifts $y$ and complex exponents $s$, `heightShiftCharacter y s` is
$\exp(-\sum_i s_i y_i)$. These are the factors appearing in the translation
rule for exponential height functions. Their linear span `heightShiftAlgebra`
is a complex algebra since adding shifts multiplies the characters. The sum
`heightOrbitSum` over permutations of $s$ belongs to this algebra by reindexing
each term as a character with permuted shift.

`exists_perm_of_heightOrbitSum_eq` proves that equality of all these sums for
$z$ and $s$ implies $z\circ e=s$ for some permutation $e$. First the characters
separate points by differentiation in one coordinate at zero. Products of
normalized differences then interpolate a function equal to one at $s$ and zero
on any finite set missing $s$. Equality of the sums extends by linearity to
all such interpolating functions. Apply it to the union of the two orbits with
$s$ removed. If the orbits were disjoint, the sum for $z$ would vanish, whereas
the sum for $s$ counts all permutations fixing $s$, including the identity.
