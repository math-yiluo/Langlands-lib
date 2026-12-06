# The norm-one Harish-Chandra action from exponential derivatives

Let a bounded complex action of the norm-one matrix group act on a normed space, and let the
complex Lie algebra act on its vectors finite under the signature compact subgroup.
`IsHarrisUnitaryExponentialDifferential` says that the real exponential orbit of each such
vector has the norm derivative prescribed by the Lie action.

For a norm-preserving action, the real mean value inequality bounds the movement of a vector
under \(\exp Y\) by a constant times \(\lVert Y\rVert\). The derivative at any time on the
one-parameter subgroup is a translate of the derivative at zero, and evaluation of the Lie
action on the fixed vector is continuous on the finite-dimensional real Lie algebra.
Given a tangent curve with tangent \(X\), left multiplication by \(\exp(-tX)\) produces a
curve with zero matrix derivative at the identity. Its local logarithm is \(o(\lvert t\rvert)\).
The movement bound then gives the same derivative for the original orbit and the exponential
orbit. This is `hasDerivAt_harrisUnitary_of_exp`.

Conjugating an exponential by a compact element changes its direction by the adjoint action.
Uniqueness of the derivative gives covariance on the real form, which spans the complex Lie
algebra. For a continuous action, the resulting covariance and tangent derivative imply the
Harish-Chandra compatibility axioms by `HarishChandraPair.isGKModule_continuousFinite`.
The latter passes from norm derivatives to linear functionals on each finite-dimensional
compact orbit span.
