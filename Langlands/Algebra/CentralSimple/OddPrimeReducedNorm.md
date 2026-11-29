# Reduced norm surjectivity in odd prime degree

`Langlands.CentralSimple.OddPrimeReducedNormStatement` asserts that the
reduced norm on units of a central simple algebra of odd prime reduced
degree is surjective over any algebraic extension of a totally complex
number field. `oddPrimeReducedNorm` proves the statement in every universe,
and `reducedNormUnits_surjective_of_odd_prime_of_totallyComplex` is its
pointwise form. The result includes degree five, which is the reduced degree
of the algebra defining an inner simply connected group of type \(A_4\).

At a nonarchimedean local field, the Artin–Wedderburn presentation and the
prime reduced degree show that the algebra is either a full matrix algebra
over the field or a division algebra. The split case uses diagonal matrices.
For a division algebra of odd prime degree \(p\) and a target scalar \(a\),
a \(p\)-th root in the local field gives a scalar with reduced norm \(a\).
Otherwise \(X^p-a\) is irreducible. Its root field has degree \(p\) and splits
the division algebra because its Brauer class is killed by \(p\) and the
local invariant multiplies by the degree under scalar extension. A splitting
field of degree equal to the reduced degree embeds in the division algebra.
The reduced norm on this subfield equals the field norm, which sends the
adjoined root to \(a\) since \(p\) is odd. A preimage of a nonzero scalar is
a unit by the criterion `isUnit_iff_reducedNorm_ne_zero`.

Over a totally complex number field, the infinite completions are
algebraically closed and all the local norms are surjective by the split
case. Surjectivity at each finite completion follows from the local
argument. `numberFieldReducedNormLocality` then gives surjectivity over
the number field. The finite-stage argument of `ReducedNormFiniteStage`
extends this to an algebraic extension because finite extensions of a
totally complex number field are again totally complex.

The number-field conclusion is the odd-prime-degree case of the
reduced-norm result in V. Platonov and A. Rapinchuk, *Algebraic Groups and
Number Theory* (1994), Theorem 1.13 and equation (6.39) in §6.7, printed
pp. 38 and 357. The local argument above uses the Brauer invariant and the
root field of a binomial.
