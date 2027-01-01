# The coefficient of the ordinary word trace

In `KPTraceCoverData`, let the rank be $r+1\ge 2$ and assume `KPMezoAssumptionOne`. Use the archimedean measure `leftHaarMeasure`, an arbitrary finite cover Haar measure $\eta$, a positive split Haar measure $\alpha$ and a Haar measure on the split quotient satisfying `ProjectionMeasure` for the ordinary norm-one Haar measure. Suppose an ordinary index `KPLinearIndex K r` is given. At a nonempty finite set $V$ containing the nontame places suppose the chosen local Haar measures project to $a_v$ times the ordinary completion measures in coordinates fixing $K$.

Then `tensorWordScale_eq_prod` proves

$$\operatorname{tensorWordScale}=\prod_{v\in V} a_v.$$

The ordinary index enters through `kpTraceLinearBoxVolume`, which computes the normalization of ordinary Haar using the factorization of a cuspidal summand.

## Two computations of the same volume

`adelicIntegralBox W` is the inverse image of `kpTraceLinearBox W` under the covering projection. Write $v$ for its real volume in `coverHaarMeasure`, $b$ for the archimedean real volume of $W$, and $f$ for the real $\eta$-volume of `finiteIntegralBox`. Let $c$ denote `coverSplitScale`, $p$ denote `traceProductScale` and $s_0$ denote `periodHaarFactor` times `kpLinearNormalization`.

* `adelicIntegralBox_preimage` identifies the preimage in the infinite and finite product coordinates with $W$ times `finiteIntegralBox`. The infinite lift projects to the identity at every finite place. `ProductAssembly.volume` then gives $pv=bf$ for measurable boxes in `traceProductScale_volume`.
* `coverSplitScale_volume` proves measurability of the box and $n c v s_0=b$ for measurable $W$ of finite positive measure. By `split_projection_apply`, projection preserves the positive scalar coordinate and acts on the other coordinate by the norm-one projection. The pushforward of split product measure is therefore the ordinary split product measure. The ordinary volume formula, `periodHaarFactor_mul_splitScale` and `kpLinearNormalization_mul_scale` give the identity. The factor $n$ undoes division by the degree in `coverSplitScale`.
* A compact neighborhood of the identity gives $b\ne0$ and hence $v\ne0$. Cancelling $v$ proves $p=n c s_0 f$ in `traceProductScale_eq`. In `tensorWordScale`, substitution leaves `selectedCoverMass` times $f$, which equals the claimed product by `selectedCoverMass_volume`.
