# Holomorphic powers of a monodromy block

Casselman and Miličić use logarithms of commuting monodromy operators to
remove multivaluedness in Appendix A.1 of *Asymptotic behavior of matrix
coefficients of admissible representations*, Duke Mathematical Journal 49
(1982), 869–930. On a generalized eigenspace a monodromy operator has the
form \(\chi(1+N)\), with \(\chi\ne 0\) and \(N\) nilpotent. Its complex powers
can be computed using the scalar logarithm and the finite binomial series
for \(1+N\).

`monodromyBlockPower` is
\(\exp(s\log\chi)\sum_{n<d}\binom{s}{n}N^n\). When \(N^d=0\),
the exponential and binomial addition formulas give the multiplicative
addition law. The powers at \(0\) and \(1\) recover the identity and the
original operator, respectively, and the powers at \(s\) and \(-s\) are
mutual inverses. Powers of two blocks commute when their nilpotent parts
commute. The proofs use the binomial identities in `NilpotentBinomialPower`.

In a normed complex algebra the powers are complex differentiable
everywhere. Lean writes each binomial coefficient as a descending
Pochhammer polynomial divided by a factorial. Differentiability then
follows from the finite sum and the scalar exponential.
