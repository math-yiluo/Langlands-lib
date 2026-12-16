# Changing the exponent in a staged principal series

The first part of the proof of Vogan, *Representations of Real Reductive Lie
Groups* (1981), Proposition 4.4.1, p. 192, compares the compact restrictions
of the outer induced summands before and after making the exponent imaginary.
Here the `imaginaryProjection` of an exponent keeps its imaginary part and
sets its real part to zero. This choice retains both imaginary components
of the exponent in induction by stages.

The isometry `compactParameterChange` identifies the two Hilbert realizations
using equality of the compact pictures. Compact elements act by the same left
translations in both. For irreducible unitary inducing data, admissibility of
the target induction therefore transports compact occurrence on Harish-Chandra
modules (`occursIn_change_of_parameter`).

For a nonpositive parameter fix the stage defined by its negative real part.
The inner exponent is already imaginary, hence `imaginaryProjection_inner`
identifies the two inner exponents. Applying induction in stages at the
projected parameter now gives `imaginaryProjection_stages`, with the same
inner series and only the outer parameter changed.

For an orthogonal decomposition of the unitary inner series, induce the
isometric inclusions using the projected outer parameter and compose with
the inverse of this equivalence. Each summand is nonzero by nontriviality of
normalized induction. Its compact types occur in the corresponding original
outer summand by the change of parameter above. This gives
`exists_imaginary_piece`, which allows compact occurrence questions on the
original summands to be reduced to nonzero subrepresentations of one series
with purely imaginary exponent.
