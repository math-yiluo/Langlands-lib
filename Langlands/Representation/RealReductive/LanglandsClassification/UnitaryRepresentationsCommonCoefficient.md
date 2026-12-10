# Unitary representations with a common coefficient

`UnitaryRepresentationsCommonCoefficientStatement` says that two irreducible
unitary Hilbert representations of a group are equivariantly isometric if they
share a matrix coefficient that is nonzero at some group element.

Let the coefficient use vectors \(b,z\) for the first representation and
\(b',z'\) for the second. In the Hilbert direct sum take the closure of the
linear span of the paired orbit of \((b,b')\). This subspace is invariant under
the unitary action, so its orthogonal projection commutes with the action. The
block of the projection from the first summand to the second gives a bounded
intertwiner \(T\). Equality of the coefficients makes \((z,-z')\) orthogonal
to the paired orbit span. If \(T=0\), the projection of \((z,0)\) has zero
second component. Its inner product with \((z,0)\) then vanishes, so the
projection of \((z,0)\) vanishes. This would make the first coefficient zero
everywhere.

For the polar isometry, the proof uses the continuous functional calculus
square root \(S=(T^*T)^{1/2}\). It commutes with the first action and satisfies
\(\|Sx\|=\|Tx\|\). Irreducibility gives dense ranges for \(S\) and \(T\),
since their ranges are invariant and nonzero. The map sending \(Sx\) to \(Tx\)
extends by `LinearEquiv.extendOfIsometry` to a linear isometric equivalence of
the two Hilbert spaces. The intertwining identity extends by continuity.
