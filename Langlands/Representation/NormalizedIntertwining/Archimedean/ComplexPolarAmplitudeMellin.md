# Mellin continuation for a complex polar amplitude

A weighted kernel on the complex plane can have a polar amplitude defined on a lifted
chart. For positive radius $s$ and $-\pi<\theta<\pi$, `HasPolarAmplitude` expresses the
kernel as $(1+s^2)^{-u-1} B((1+s^2)^{-1/2},\theta)$. The angular average uses Lebesgue
measure on $(-\pi,\pi)$ without a normalization factor.

For an almost everywhere strongly measurable kernel and a continuous amplitude
satisfying `HasPolarAmplitude`,
the kernel is integrable when $\operatorname{Re}u>0$. The proof bounds the amplitude on
$[0,1]\times[-\pi,\pi]$ and uses the zeroth moment from `ComplexRankOneMoments`.
For an integrable kernel satisfying the polar identity, the polar Jacobian and
Fubini reduce its integral to the radial formula in `ComplexRadialMellin` when
the Jacobian-weighted pullback is almost everywhere strongly measurable on the
polar target. This gives the Mellin transform of the angular average at $2u$.
Continuity of the amplitude supplies the pullback measurability because the
polar identity identifies it on the target with a continuous function.

Continuity of the amplitude gives continuity of the average. Smoothness of the
amplitude on $(-1,1)\times\mathbb R$ permits differentiation under the angular integral
by `SmoothIntervalIntegralOn`. Iterating this identity bounds the derivatives of the
average by $2\pi$ times the corresponding bounds for the amplitude.

`polarAmplitudeNumerator` applies `EndpointMellinNumerator` at $2u$. For a globally
continuous amplitude smooth on the open strip, the numerator is holomorphic for
$\operatorname{Re}(2u)>-(n+1)$. If the value space is complete and the continuous
kernel satisfies `HasPolarAmplitude` with that amplitude, then on
$\operatorname{Re}u>0$ the numerator equals the kernel integral multiplied by
$\prod_{j=0}^{n}(2u+j)$. For amplitudes smooth on the strip, on each compact subset of
the continuation half-plane the numerator norm is bounded by a constant times a common
bound for the amplitude on $[0,1]\times[-\pi,\pi]$ and for its radial derivatives through
order $n+1$ on $[0,1/2]\times[-\pi,\pi]$.
