# Continuity of the Harris unitary coefficient action

The module `Langlands.Shimura.Unitary.HarrisUnitaryCoefficientContinuity` derives continuity
of scalar matrix coefficients from the entrywise differential condition
`IsHarrisUnitaryDifferential` in `UnitaryArchimedeanCoefficient`. It uses the product topology
on the matrices and the induced group topology. The coefficient space needs only its complex
vector space structure.

The results hold for every matrix size `n : ℕ`. For `n ≥ 1` the real group has distinguished
factor `U(n − 1, 1)` with maximal compact `K₁ = U(n − 1) × U(1)`. This factor is noncompact
for `n ≥ 2`. The other factors are `U(n)`. At `n = 0` all the matrix groups are trivial.

`harrisUnitaryMatrixEntry` is an individual coordinate projection of a matrix tuple.
`continuous_harrisUnitaryMatrixEntry` proves its continuity. Suppose a scalar coefficient
is discontinuous at the identity. Its displacement then exceeds or equals some fixed
`ε > 0` arbitrarily close to the identity. For each nonzero real `t` choose such a group
element whose displacement in every matrix entry is below `t²`. Finiteness of the matrix
coordinates allows all these inequalities to hold simultaneously. Set the value of the
resulting curve at zero to the identity. The quadratic bound gives a zero derivative at zero
in every matrix entry by the little-o criterion. The differential condition implies
continuity of the scalar coefficient along this curve at zero, contradicting the lower bound.

`IsHarrisUnitaryDifferential.continuous_matrixCoefficient` extends this argument to all
group elements by left translation and composition of the linear functional with the
action at the translate. `IsHarrisUnitaryDifferential.continuous_complementMatrixCoefficient`
applies it to a subrepresentation of `harrisFactorComplementRep`. A linear functional
on the subrepresentation extends to the original coefficient space, and the action on the
subrepresentation is the restriction of the original action.
