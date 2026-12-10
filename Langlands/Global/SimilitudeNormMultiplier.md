# Reduced norm and multiplier on unitary similitude points

Let \(E/F\) be a separable quadratic field extension and let \(B\) be a central simple
\(E\)-algebra of reduced degree \(n\). Let \(\sigma\) be an \(F\)-linear involution
of \(B\) that induces the nontrivial automorphism of \(E/F\).

For a commutative \(F\)-algebra \(R\), `normMultiplierTarget` is the group of pairs
\((x,c)\in(E\otimes_F R)^\times\times R^\times\) satisfying
\(x\bar x=(1\otimes c)^n\). The equation comes from applying reduced norm to the
similitude equation \(g\sigma_R(g)=c\). The Lean proof uses `relativeReducedNorm_involution`
for the involution on the norm, `reducedNorm_scalar` for the power of the multiplier
and `UnitaryPoints.tensorEquiv` to identify the two scalar extensions of \(B\).

The resulting `normMultiplierMap` sends \((g,c)\) to \((\operatorname{Nrd}g,c)\).
The isomorphism `specialUnitaryEquivNormMultiplierKernel` identifies its kernel
with `specialUnitaryPoints` by forgetting the multiplier. Its inverse restores
the multiplier \(1\).

The target depends only on \(E/F\) and \(n\). The theorem `adjoint_apply_center`
shows that replacing \(\sigma\) by the adjoint \(b\mapsto h^{-1}\sigma(b)h\) of
a \(\sigma\)-symmetric unit \(h\) preserves the action on the center, since that
action takes values in central scalars. Thus the original and twisted maps take
values in the same target on every coefficient algebra.
