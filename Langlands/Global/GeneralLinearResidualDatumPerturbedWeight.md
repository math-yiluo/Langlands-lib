# Laplace weights on compact perturbations of strips

`DatumGramContour.laplaceWeight_perturbed_strip` extends `laplaceWeight_strip` to parameters of the form $D.\mathrm{lineParameter}(x,u,w,\zeta)+s$ for arbitrary $s$ in a fixed compact set of complex block parameters. The profile is smooth and compactly supported, the interval chart matches the ranks, $u$ is a unit vector and the real part of $\zeta$ lies in a fixed closed bounded interval. For each natural exponent $p$ the norm of the weight multiplied by $(1+\|v\|)^p$ is bounded uniformly, where $v$ is the **original** imaginary centre coordinate of $(w,\operatorname{Im}\zeta)$.

This is a derived estimate for bounding cleared Weyl sums on auxiliary discs. The proof uses `compactHeightLaplace_uniform_decay` on the compact image of the real interval times the perturbation set. For a real height matrix $T$, `blockFrequencyShift` is the imaginary part of the additional height parameter divided by $2\pi$. Its continuity gives a bound $B\ge 0$ for its norm on the compact set. If the original frequency is $t$ and its change is $v'$, then
$$
1+\|t\|\le (1+B)(1+\|t+v'\|).
$$
This gives `laplace_perturbed_frequency_decay` even for a singular matrix. For an injective plane frequency map, `laplace_perturbed_strip_decay` takes a linear left inverse and uses its norm to transfer the estimate to the centre. In the product of the two transforms defining the weight, `injective_planeFrequency` applies on the source side and the estimate of order zero suffices on the target side.
