# Central characters of the constituents of an elliptic expansion

`divisionScalarToCenter` is the scalar inclusion on units of a division algebra. When the division
algebra is central, each central unit comes from a nonzero scalar. This follows by identifying the
center of the unit group with the units of the ring center.

`Corresponds.scalar_mul` transports a matched pair by the same scalar unit at both groups. If the
scalar is `s`, the reduced characteristic polynomial changes by `P(X) ↦ s^n P(X/s)`. On the split
side, evaluating the characteristic polynomial at `s y` factors `s` from the whole matrix
`s y I - s g`, producing the same power of `s` in its determinant. The transformed reduced
characteristic polynomial is separable, which, together with the polynomial equality, gives the
match.

`scalarCharacter_eq_of_ne_zero_coefficient` applies this translation to an elliptic expansion.
For a chosen scalar `s`, the coefficient of the `j`-th division character in the difference
between the translated expansion and the original expansion times the split central character is
`a j * (ω j s - ωπ s)`. The split-side local values transform by the scalar action on character
distributions. The division characters are traces, and their transformation follows from
linearity of trace. Linear independence on the matched regular set forces the difference
coefficients to vanish. Thus each term with `a j ≠ 0` has the same character on scalar units as
the split representation.

This is the preliminary reduction to the common central character used when applying the
fixed-central-character orthogonality relations of Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, §A.3 and §B.1.f
(printed pp. 50–60 and 81).
