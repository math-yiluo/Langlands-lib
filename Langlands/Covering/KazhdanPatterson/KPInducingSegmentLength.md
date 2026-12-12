# Excluding several inducing segments

`InducingScalar.length_one` combines the one-direction estimate `strict_bound` with the scalar formulas for metaplectic tensor products to obtain the length restriction needed for Zou, Proposition 3.16.

Suppose a nonzero map from $X$ to a product of segment heads is given, and twisting $X$ by $\chi$ makes it square integrable. Assume the weights from `KPInducingSegmentOrder` are nonincreasing, with $t>0$ the norm of the twist per diagonal coordinate. The ambient central character $\omega$ acts on the product. Applying the intertwiner to the twisted central action shows that $|\chi\omega|=1$ on the scalar-power lift. Use a comparison with trivial cochain to apply `character_scalarPowerLift_eq_prod`. Each head contributes its `segmentScalarProduct` by `kpScalarPowerValue_of_head`. Thus the product of the quantities

$$f_i=t^{\deg \Delta_i}|\operatorname{segmentScalarProduct}(a,\Delta_i)|$$

is one. If $f_0<1$, then `weight_pow` forces the first weight to be less than one. All other weights are at most that first weight, so every other $f_i$ is at most one. This contradicts the product formula and proves `first_ge_one`.

If a second block exists, take the powered lift on the first block alone. Its projected valuations are nondecreasing, with first entry below one and second entry one. `powered_action` relates this lift to the section lift used for the scalar value. Their discrepancy has unit norm since it is an $n$-th root of unity. By `blockScalarPower_action` the same scalar acts on the inducing tensor. Applying `strict_bound` would therefore give $f_0<1$, a contradiction.
