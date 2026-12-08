# A sum of squares for comparing Langlands exponents

The sum of squared real exponents is invariant under reordering and additive under
concatenation. For a real inducing block of rank two, its exponent enters the list twice.
The comparison lemma works on the resulting lists of real numbers, and also applies to the
real parts of complex inducing exponents.

Suppose the first list has nonincreasing entries, its initial sums are bounded by those of
the second list, and the total sums agree. Write \(a_i\) for the first list, \(b_i\) for the
second, and \(d_i=b_i-a_i\). Summation by parts gives \(\sum_i a_i d_i\ge 0\), since the
initial sums of the differences are nonnegative and their total is zero. For any common
shift \(v\), expanding the difference of the sums of squares gives
\(\sum_i d_i^2 + 2\sum_i a_i d_i\). This is nonnegative, and is positive as soon as one
initial sum inequality is strict.

For a real constituent, the identity matrix gives equality of the total exponents.
The tail inequality at the ends of the exponent tie classes gives the initial sum
inequalities there. Concavity extends them to all positions. If the constituent is a
quotient of a proper stable submodule, `realLanglandsConstituentDominance` gives
strictness at some position. These inequalities apply the sum of squares comparison
to the rank-repeated real exponents.
