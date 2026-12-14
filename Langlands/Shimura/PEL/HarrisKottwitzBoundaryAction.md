# The reduced action and the tangent determinant condition

The Witt dual has coordinates given by evaluation on the integral basis. `reducedPull_eval` shows that precomposition by an integral endomorphism acts in these coordinates by multiplication by `reducedPull`. Lifting a functional on the Frobenius quotient proves `reducedPull_tangent` for a tangent action specified on quotient representatives.

Suppose the integral endomorphisms extend to the pullbacks of `PeriodPull` along a ring map. The rational pullbacks reverse products. Injectivity into the fraction field, checked in basis coordinates, gives the same laws integrally. Precomposition reverses the order again. Since every residue vector lifts, this proves that the reduced action `boundaryAction` is a ring homomorphism.

`integral_adjoint` restricts the rational adjunction identity to the integral lattice by base change. Evaluating `boundaryDuality` on lifts then proves `boundaryAction_adjoint`.

For the Harris order, `boundaryGenerator` assumes an unramified geometric splitting, compatible residue specialization, the integral frame with its rational Frobenius and adjunction identities, the half-dimension equality, and an action on the quotient dual satisfying the comparison on representatives and the evaluated determinant condition. Over an infinite residue extension the preceding identities verify the hypotheses of `generator_of_tangent` for `boundaryTangentPair`. This gives the cyclic vector in the matrix coordinates used by `periodGenerator`.
