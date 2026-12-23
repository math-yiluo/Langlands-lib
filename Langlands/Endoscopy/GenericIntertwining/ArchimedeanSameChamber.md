# The integral when the two chambers coincide

If the positive directions of two labels agree, their ratio has no
inversions. Indeed every positive source root, transported back to the
common split part and rescaled onto its ray, belongs to the positive
directions at the second label. `CompactLabel.empty_of_same` gives this
implication without a reducedness hypothesis.

For a general lift with no inversions and with opposite representatives,
`class_eq_one` identifies every integration class with the identity
class. The proof applies `contracts_of_inversions` with the zero vector.
The resulting conjugation flow is constant and tends to one, so its
initial value equals one. This forces the representative to be one.

Suppose the measure has mass one and satisfies `MeasureLaw`.
`carries_of_empty` uses equality in the quotient to give the radical
inclusion in `Carries`. Evaluating the measure transformation for a
split element on the whole space shows that its positive exponential
factor is one. Taking real values and using injectivity of the exponential
gives equality of the two transported half sums.

`RatioIntegral.Trivial` requires mass one and a multiplier equal to one
on a nonempty open set. With unitary inducing data and coincident chambers,
`Trivial.translate` constructs a normalization by the translation family.
On the given open set the integral agrees with translation wherever both
families are regular. Meromorphic uniqueness then gives the required
agreement. In the convention for induced functions the evaluation at
\(g\) is the input at \(g a_j a_i^{-1}\). For equal labels this argument
and uniqueness of specialization give `Trivial.identity` for every
normalization at every imaginary twist.
