# Specialization of Serre's normalization defect

`Langlands.AlgebraicGeometry.serreDeltaSpecialization` proves
[`SerreDeltaSpecializationStatement`](SerreDeltaSpecialization.md).
For a generically étale finite flat curve cover $Y\to X\to A$ as in
`IsGenericallyEtaleCurveCover`, with $A$ Noetherian, let the image of
the geometric point $a$ specialize to that of $b$. For the given
normalizations $\xi$ of $Y_a$ and $\eta$ of $Y_b$ the conclusion is

$$
\operatorname{serreDelta}(Y_a,\xi)\le
\operatorname{serreDelta}(Y_b,\eta).
$$

## A single bound for the two normalizations

The cover gives a reduced projective curve family over each of the
two algebraically closed fields. `simultaneous_over_field` shows that
the supplied individual normalization is simultaneous over its field.
Indeed, each fibre inclusion over a field is an isomorphism, so the
curve is reduced of dimension at most one and the dense isomorphism
open stays dense in every fibre. The characterization `curveNormalization`
gives birationality. Finiteness gives properness and bounds the dimension
of the Noetherian normal source by one. Its integrally closed local
domains then give regularity, and regularity over the algebraically
closed field gives smoothness.

Choose the discriminant divisor on $X$ by `existsUnique_discriminantDivisor`.
It is a finite relative divisor, as is its pullback $J$ along the finite
flat cover. By `IsDiscriminantDivisor.admitsBound` in
[`NormalizationModuliProof`](NormalizationModuliProof.md), $J$ bounds
both simultaneous normalizations.

## The specialization argument

Apply [`SerreDelta.specialization_of_bound`](SerreDelta/Comparison.md).
For either normalization the defect plus the degree of its numerator
subscheme equals the degree of the denominator subscheme cut out by $J$.
Over a valuation ring realizing the specialization, the denominator and
the schematic closure of the general numerator have constant degree.
After passing to a common field at the special point, the special
normalization has maximal numerator ideal. Its numerator subscheme
therefore has degree at most that of the general numerator subscheme.
The two degree identities give the claimed inequality.
