# Uniform Cartan orbital bounds from positive Schwartz functions

In *Discrete series for semisimple Lie groups II* (1966), Theorem 5,
Harish-Chandra bounds a positive orbital weight using uniform bounds
for compactly supported test functions. The passage to the integral
of the weight uses positivity.

`HasSchwartzMajorizingSequence` describes the approximation used here.
The tests are nonnegative Schwartz functions increasing pointwise. Their
supremum dominates the norm of the weight, and each seminorm in a given
finite list is uniformly bounded along the sequence.

`exists_normalizedAbsoluteCartanOrbitalIntegral_bound_of_majorants`
uses the order-zero seminorm estimate in rank-one invariant integral
regularity. For a nonnegative test, the norm of its invariant integral
on the regular cover equals the absolute orbital integral times the
square root of the absolute discriminant. The real-root sign has
absolute value one there. Monotone convergence bounds the orbit integral
of the weight using the same constant for every regular parameter of
the Cartan. Positivity of the discriminant gives absolute integrability
at each such parameter.
