# Spectral fractions for the two reflection multipliers

`SpectralFraction.reflection` gives a rational expression for the
normalizing multiplier of the raw integral in AGIKMS, Theorem 6.5.1,
p. 114. It applies both to the associated Artin representation of the
residual Arthur parameter and to the Langlands parameter of the
residual representation. The ground field determines the residue
cardinality $q$. The result is a formula in $t=q^{-s}$ of the form

$$ c t^m P(t)/Q(t),\qquad P(0)=Q(0)=1. $$

Here $c$ is a unit and $m$ is integral. `grade` uses the actual Euler
polynomial on the inertia-fixed monodromy kernel, with $t^w$ in the
numerator and $q^{-1}t^w$ in the denominator for a grade of weight $w$.
`ArithmeticPairEpsilonExistence.conditionalEpsilonValue_monomial`
provides the power and the constant at zero for the full epsilon factor,
including its quotient correction. The power is multiplied by $w$.

The construction multiplies the fractions for the induced mixed grade
and the pure grade, then multiplies by the inverse of `weylLambda` for
the specified inversion fields and self-dual measure. It uses the same
pointwise field operations as `gradedMultiplier`, with no cancellation
at common zeros. `right` proves simultaneous nonvanishing of the
polynomials and the multiplier in a sufficiently far right half-plane.
This calculation precedes the realization of the fraction on a character
torus and the meromorphic specialization of the diagram at zero.
