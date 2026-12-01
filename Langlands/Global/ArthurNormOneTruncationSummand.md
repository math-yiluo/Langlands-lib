# Integrating one summand of Arthur truncation

The pairing of a rapidly decreasing test with one parabolic term of Arthur
truncation is an instance of unfolding on the norm-one group.
`integrable_cutoffSummand_and_integral_eq_zero` assumes a bound for the test
times every nonnegative power of the matrix height on a choice of quotient
representatives. It also assumes that the constant term of the test vanishes
where the parabolic cutoff is nonzero.

The proof forms the product of the test with the conjugated cutoff kernel.
The kernel is the constant term of the second factor times the chamber cutoff.
Both constituents are invariant under the adelic radical and the rational
points of the parabolic. The summable cutoff majorant for the kernel, multiplied
by the rapid decay bound for the test, bounds the periodization in absolute
value on the quotient representatives. This is the integrability hypothesis
of `integrable_periodize_normOne_and_integral_eq_zero`.

The normalized radical integral of the product is the constant term of the test
times the conjugated kernel. When the cutoff is zero, the kernel is zero. When
the cutoff is nonzero, the assumed constant-term vanishing applies. The
unfolding lemma then gives a zero pairing. Rational invariance factors the
test out of the periodization, and complex conjugation commutes with the coset
sum as a continuous linear equivalence over the reals.

`tsum_cutoffKernel_full_eq` treats the whole-group parabolic. Its chamber cutoff
is one, its radical is trivial, and its rational coset space has one element.
The periodization therefore evaluates to the original rational-invariant
function.

This is the termwise argument in Arthur, *A trace formula for reductive groups
II* (1980), Lemma 1.3, pp. 91–92. The domination is the cutoff estimate of
Arthur, *A trace formula for reductive groups I* (1978), Corollary 5.2,
pp. 936–937, in the form provided by `exists_chamberCutoff_cosetMajorant`.
