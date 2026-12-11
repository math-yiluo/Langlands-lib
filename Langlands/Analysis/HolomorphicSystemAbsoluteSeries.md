# Absolutely summable exponential-polynomial series of logarithmic systems

Casselman and Miličić, *Asymptotic behavior of matrix coefficients
of admissible representations*, Appendix A.1, Theorem A.1.4
(pp. 922–923), use commuting monodromy to express solutions of
logarithmic systems using complex powers, logarithmic polynomials
and holomorphic amplitudes.

The proof applies `hasAbsolutePolydiscTaylorSeries` to each
holomorphic amplitude of a joint monodromy block. A Taylor
monomial in the exponentiated coordinates shifts the exponential
weight by its natural multi-index. Multiplication by the
logarithmic polynomial and the base exponential preserves
absolute summability at each fixed logarithmic coordinate.

`hasAbsoluteLogarithmicSeries_on_polydisc_of_solution` applies this
construction on the entire polydisc when the coefficients are continuous
there. The common growth rate on inner domains gives the same pole
clearing monomial on every smaller polydisc.

The solution is a finite sum of its components in joint generalized
eigenspaces. The series is indexed by the product of those finitely
many components and all natural multi-indices. The series of norms
is summable on this product, and summing by component recovers the
solution. The logarithmic polynomial in each component uses a
fixed finite set of binomial polynomials for every Taylor index.
