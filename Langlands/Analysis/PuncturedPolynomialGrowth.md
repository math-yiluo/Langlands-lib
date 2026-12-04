# Polynomial growth on the complement of a finite subset of the complex line

Suppose \(f\) is holomorphic on \(\mathbf C \setminus S\) for finite
\(S\), and \(|f(z)| \le C\max(1,|z|)^d\) there. The theorem
`exists_polynomial_of_finite_punctures_and_growth` produces a
polynomial of degree at most \(d\) agreeing with \(f\) on this domain.

The proof fills one puncture at a time. On a disk about a puncture
with all other punctures removed, the growth bound gives a local
bound. The removable singularity theorem gives a holomorphic value
at the puncture. The inequality passes to that value by continuity.
For the resulting entire function, the Cauchy estimates show that
the Taylor coefficients of degree greater than \(d\) vanish.
