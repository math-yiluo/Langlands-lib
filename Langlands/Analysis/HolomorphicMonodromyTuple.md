# Complex powers of commuting monodromy blocks

The monodromy of a logarithmic system on a punctured polydisc has one
commuting generator for each coordinate. Casselman and Miličić combine
their powers to form the period factors preceding equation (3) in
Appendix A.1 of *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Mathematical Journal 49 (1982), 869–930.

`monodromyTuplePower` multiplies the powers associated with each
coordinate on a joint block. The normalized nilpotent parts commute,
so `Finset.noncommProd` can take the product without a choice of order.
The addition law follows from the one-block addition law and
distributivity of the commuting product. The tuple power at a vector
supported on one coordinate is the power of that block. The tuple
power at the negative of a parameter is the inverse of the tuple
power at that parameter.

In a normed complex algebra Lean proves differentiability by induction
on the finite coordinate set. Each factor is the composition of a
coordinate projection and `monodromyBlockPower`.
