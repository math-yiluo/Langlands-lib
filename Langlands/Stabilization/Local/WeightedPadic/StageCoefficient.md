# Comparing coefficients along a height projection

The lemmas in `StageCoefficient` turn the
[coefficient identity](IntertwiningCoefficientProof.md) into a comparison
at unitary parameters where the denominators are nonzero. They are used for the two systems of
heights in [StageDirection](StageDirection.md).

## Clearing two denominators

Let \(\rho:B\to A\) be an additive map. Write \(p=d*f\) on \(A\) and
\(p'=d'*g\) on \(B\), with the two numerators and denominators supported
on given finite sets. Suppose the sum of \(g(y)\) over \(\rho y=x\)
exists and equals \(f(x)\) for each \(x\).

`grouped` shifts the fiber sum by each denominator index \(z\) to
identify the sum of \(p'\) over \(\rho y=x\) with
\(\sum_z d'(z)f(x-\rho z)\). Summing over \(x\) gives \(\sum_y p'(y)\)
because \(p'\) has finite support. In `cross_sum`, convolving this identity
with \(d\) gives the same series as summing
\(\sum_z d'(z)p(x-\rho z)\) over \(x\). Indeed, the two inner expansions
agree by interchanging finite sums and commuting the two translations.
Uniqueness of the sum gives
\[
  \Big(\sum_z d'(z)\Big)\Big(\sum_x p(x)\Big)
  =\Big(\sum_z d(z)\Big)\Big(\sum_y p'(y)\Big).
\]
There is no global summability hypothesis on \(f\) or \(g\).

## Applying the identity to integrals

`transfer` takes a homeomorphism \(j\) carrying the first measure to
\(c\) times the second, with \(c>0\). Assume the heights satisfy
\(\rho(q'(ja))=q(a)\) and the scalar integrands satisfy \(g(ja)=f(a)\).
Each compact \(q\)-fiber maps to the corresponding projected fiber.
Local constancy and finiteness of measure on compact sets give
integrability there. Partitioning it into the countably many \(q'\)-fibers
and changing variables identifies the sum of the refined integrals of
\(c g\) with the outer integral of \(f\).

`evaluated_of_den_ne` multiplies each tested numerator coefficient by its unitary
phase. Multiplicativity splits this phase between the denominator index
and the residual height. The latter phase is constant on the integration
fiber and can be moved inside the integral. The sum of the tested
coefficients is the denominator value times the tested value of the
operator, since this denominator is nonzero. The lemma `evaluated`
specializes the identity to regular parameters.
