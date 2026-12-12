# Finite central frequencies in a logarithmic series

The equivalence `jointLogarithmicFrequencyFiberEquiv` identifies a joint
frequency fiber with the fiber of the central weight map inside a fixed
active frequency fiber. The theorem `eq_sum_jointFrequencyFiber` uses that
equivalence to split the sum over the active fiber into a finite sum of
joint-fiber sums when only finitely many central frequencies occur.

The reconstructed joint polynomials come from finitely many sampling nodes.
Theorem `summable_norm_logarithmicPolynomialReconstruction` proves absolute
summability at any point whose active coordinates are at most the corresponding
coordinates of each node. A finite integer-shift cover uniformly bounds the
exponential of the weight applied to the difference between the point and the
node. The absolute sums at the nodes therefore majorize the reconstructed
absolute sum at the point.

These are functional-analytic steps in the comparison between chamber and
standard face coefficients in Casselman and Miličić, *Asymptotic behavior of
matrix coefficients of admissible representations*, Duke Mathematical Journal
49 (1982), §6.
