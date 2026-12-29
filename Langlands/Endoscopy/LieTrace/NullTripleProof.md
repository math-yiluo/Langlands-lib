# Proof of the rational triple assertion

The coefficients of the characteristic polynomial of the adjoint endomorphism
are polynomials in linear coordinates. They are continuous and invariant under
Lie algebra automorphisms. By `NullDirection` they take their values at zero,
so `forall_eval_adjointCharacteristicCoefficient_eq_zero_iff` gives nilpotence
of the adjoint action.

For a central Lie vector the tangent centralizer is full by the adjoint
bracket formula. As in the center argument of
`GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof`, represent the centralizer
as a closed subgroup, use Cartier smoothness in characteristic zero, and use
connectedness of the ambient group to conclude that the centralizer is the
whole group. The rational stabilizer comparison now gives pointwise fixation
of the Lie center.

Reductivity gives central radical. The projection onto the center along the
derived algebra is invariant under automorphisms fixing the center pointwise.
If the central projection were nonzero, composition with a separating linear
form would give a continuous scalar invariant distinguishing the vector from
zero. The vector therefore belongs to the derived algebra.

That algebra has nondegenerate Killing form. Apply
`isNilpotent_ad_iff_derivedPart` and `derivedPart_coe` to get nilpotence on it.
The theorem `jacobsonMorozov` produces a triple there because the vector is
nonzero. Coercing the three bracket equations and the nonvanishing of the
Cartan element proves the assertion in the ambient Lie algebra.
