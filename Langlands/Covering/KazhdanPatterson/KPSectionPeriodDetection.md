# Nonvanishing of a split linear orbital period

The comparison of split averages in `KPSectionTensorComparison` uses a
nonzero linear period. This module gives an internal sufficient condition
for that step. Let $x$ be a rational matrix whose $n$th power is regular
elliptic. Assume the linear tensor is continuous with compact support,
and that at almost all places the local function is one on the prescribed
level subgroup.

`KPSectionOrbitDetection x f` says that every local factor is nonzero at
the local image of $x$. On each conjugate multiplied by a local coordinate
of the positive split scalar, its value divided by that initial value
must be a nonnegative real number. This allows the initial values to
have varying complex phases.

`kpSectionLinearPeriod_ne_zero` proves nonvanishing for Haar measure on
the positive split coordinate and the orbital measure from the given
geometric measures. Both the tensor at $x$ and the tensor on a translated
orbit reduce to products on a common finite set by the level hypothesis.
Thus the quotient is real and nonnegative, and at the initial point it
is one. The map from the product of the split coordinate and the orbit
quotient is a closed embedding by the closed rational orbit theorem and
the split homeomorphism. Pulling the tensor back gives a continuous
compactly supported function. The product measure is positive on
nonempty open sets, so integrating the real part of the quotient gives
strict positivity. Fubini identifies the unscaled integral with the
period.
