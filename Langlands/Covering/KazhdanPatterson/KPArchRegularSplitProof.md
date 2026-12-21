# Compatibility of the corrected power with positive scalars

`kpArchRegularSplit` proves `KPArchRegularSplitStatement`.

The split section is a scalar unit in each infinite coordinate by `Matrix.GeneralLinearGroup.map_scalar`. It commutes with every input $g$, so the $n$-th power of $p(z(t))g$ is $p(z(t^n))g^n$. Multiplication by these scalars preserves regular semisimplicity and leaves the Weyl discriminant unchanged at each place.

By `power_continuousAt` the corrected power is continuous at each point of this scalar path when $g^n$ is regular everywhere at infinity. Both the corrected power along the path and $z(t^n)$ times the original corrected power are continuous lifts of the same map under the pure archimedean projection. The positive scalar group is connected and the lifts agree at one. The covering map uniqueness theorem identifies them. The two Weyl products are invariant, so this also gives the translation formula for the pullback.

For the rational orbit, `corrected_family` supplies the signs for all tuples of centralizer cosets. Conjugation and base change preserve regularity of the power on this orbit. Moving the constant Weyl products under the two integrals reduces the proof to pointwise equality. Apply the translation formula, identify the corrected power with the joint star orbit, and cancel the nonzero Weyl product of the regular input using `orbit_weights` and `orbit_weight_ne_zero`. This argument works with the total Bochner integral.
