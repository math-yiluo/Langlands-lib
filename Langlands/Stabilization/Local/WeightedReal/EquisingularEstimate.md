# Absolute estimates and convergence at real equisingular elements

`EquisingularEstimateStatement` concerns a real twisted Levi point $p$ for
which the neutral algebraic centralizers in the Levi and in the ambient
group agree under the Levi inclusion. Fix a continuous unitary character
$\omega$, Haar measures on the group and on the real points of the neutral
Levi centralizer, and the corresponding quotient measure $\nu$ in the
ambient group. The weighted densities use `weightedOrbit`, with the zero
convention if the denominator acts by a nontrivial character.

For every compact set $K$ one integrable function on that quotient bounds
$|\omega(x)|\,|v_L(x)|$ for all larger Levi spaces $L$ when the perturbed
conjugate lies in $K$, eventually along the regular approach. Moreover,
there is $c_K\ge0$ such that for all sufficiently small heights $H$,
including zero, all $L$ and every continuous function $f$ supported in $K$
with $|f|\le b$, the density is integrable and
\[
  \int |\mathrm{density}(\omega,p,f,H,L)|\,d\nu\le c_K b.
\]
This estimate precedes multiplication by the ambient discriminant root.
For each smooth compact test the equisingular density is integrable and
every discriminant-normalized perturbed integral is continuous at zero.
No condition on the correction vectors enters these estimates.

If the original and modified correction vectors are both zero, both sums
tend to `equisingularJ` as $H\to0$, and `arthurJ` and `weightedJ` computed
along the regular approach both equal that value. The zero-vector condition
holds, for example, for empty `realRoots`. The statement makes that condition
on the vectors explicit because `RealCorrection` allows input root data.

These are analytic consequences of the geometry of the equisingular
integral in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186 and II.1.5(1), applied to the real
case in V.1.3, p. 474. Compact control modulo the Levi and local finiteness
of the original orbital measure provide domination even at nonsemisimple
points.
