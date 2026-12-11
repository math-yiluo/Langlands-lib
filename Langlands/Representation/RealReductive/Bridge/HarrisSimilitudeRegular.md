# The adjoint discriminant of the Harris similitude group

The generic adjoint operator on the real Lie algebra has the same
characteristic polynomial after extending scalars to \(\mathbb C\).
In the Harris complex chart the operator is the identity on the
multiplier coordinate and conjugation by the matrix tuple on the
remaining coordinates.

The factor \(t-1\) from the multiplier contributes one to the root
multiplicity at \(1\). On the matrix tuple, the generalized \(1\)-eigenspace
for conjugation agrees with the generalized zero eigenspace for the
commutator operator. The rank bound for matrix algebras therefore gives a
lower bound for the trailing degree of the shifted adjoint polynomial.
The bound is attained at the norm-one representative of every Harris
regular semisimple point, by `natTrailingDegree_adjoint_normalized`.

Regular elliptic approximation of the identity gives a regular semisimple
point with multiplier one. A continuous curve of multiplier-one points
joins it to the identity, so the bound is attained in the identity
component. This identifies the coefficient index in `weylDiscriminant`.
At a normalized regular semisimple point this coefficient is the first
nonzero coefficient, which proves `harrisSimilitude_isRegular_normalized`.
