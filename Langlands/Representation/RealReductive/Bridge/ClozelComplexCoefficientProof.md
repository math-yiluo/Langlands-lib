# Realizing the tensor coefficient on Hilbert space

`clozelComplexCoefficient` proves `ClozelComplexCoefficientStatement`. Write
`n = m + 1` and use `UnitaryEulerPoincare.tensorHom`, the tensor product of
the determinant-twisted model at `g` with the same model at the reversed
conjugate transpose of `g⁻¹`. Continuity follows from `continuous_hwTwist`,
continuity of inversion, and real linearity in finite dimension of the
anti-involution.

For an arbitrary curve in `IsComplexTangent`, assemble its entry derivatives
into a matrix derivative. The derivative of ring inversion at one is negation.
Using `matrixOf_dualHom_apply`, conjugate and reverse the transposed entries
of that derivative. Apply `hasDerivAt_modelHom` to both factors and the
product rule to each tensor entry. This extends the exponential calculation
of `hasDerivAt_tensorHom` to every curve in the statement.

Transport matrices to bounded operators on Euclidean space indexed by pairs of
model coordinates. Differentiating the matrix-vector product coordinatewise
and applying the continuous change of coordinates gives the orbit derivative.
The differential is `tensorLie` conjugated by the same equivalence. Pulling
back invariant subspaces proves irreducibility by `tensorLie_irreducible`.
Transporting the vector of `tensorLie_highestWeight` gives the weight
`fun b => baseChangeWeight κ (!b)`.

Finally lift `twistMatrix` to the same space. Its intertwining and involution
identities follow from `twistMatrix_mul_tensorHom` and
`twistMatrix_mul_twistMatrix`. This supplies the twisted coefficient used in
the comparison of characters up to sign in Clozel (1991), printed p. 125.
