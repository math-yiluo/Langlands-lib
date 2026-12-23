# Concentration after grouping the matching terms

`probeIntegral` integrates a kernel on a moving vertical plane against
`pairedProbe`. Suppose the planes have real parts $(1+T^{-1})\Re s$ and
admit the stabilizer isometries, the imaginary part of $s$ comes from a
centre, and the source and target tilts are uniformly bounded. Consider a
finite family of integrable terms, each with a permutation $\tau_i$ and
scaled growth bounded by a constant times $T^q(1+\|z\|)^N$.

`tendsto_sum_probeIntegral` needs a local estimate only for the stabilizer
sum of the **sum** of the terms with $(-\overline s)\circ\tau_i=s$.
If this satisfies `HasLocalPlaneBound` with order $m$ and
$\max(q-m,0)<k-1$, the sum of probe integrals of power $k+N+m$ tends to
zero, first in the subdivision index and then in $T$.

For each nonmatching term `tendsto_pairedProbe` applies directly. If the
matching set is nonempty, choose one index in it. All matching tests agree
by `heightConcentration_reflected`, so finite summation gives one integral.
The tilt bound guarantees integrability of the products. By
`HasOrbitIsometries.integral_probe` the integral of the stabilizer sum is
the group order times this integral. Finite summation and the isometries
preserve the growth bound. Apply `tendsto_pairedProbe` to the stabilizer
sum and divide by the nonzero order. For the empty set the sum is zero.

`mem_concentrationGram_of_orbit` applies this estimate to a Gram kernel
represented at each scale by a sum of plane entries. For every fixed
translate $u$, insert `weylHeightTest` at $(0,u)$ into the kernels before
taking the local bound. Its modulus is bounded uniformly on the moving
planes since the real parts stay bounded. The conjugated Gram test is then
the sum of probe integrals by `conj_gramTest_planeEntry`. Conjugating the
limit gives membership in `concentrationGram`.
