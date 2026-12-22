# Dual norms and the transfer parameter

`DiagramParameter.orbitSum` is the sum of the translates of a coroot
through one minimal period of the twist. This is the cocharacter in
`DiagramRootOrbit.dualNorm`, defined here for every root index. It lies
in the integral coroot lattice and is fixed by the twist.

`norm_iff` is an integral criterion for the parameter identity used in
`DiagramLieGalois`. Suppose the twist $\theta$ preserves the base. Two
complex dual torus points agree on the orbit sums of the simple coroots
if and only if their difference in additive notation is
$\alpha+t-t\circ\theta$, with $\alpha$ trivial on the coroot lattice.
This compares individual points and imposes no group law on a choice of
corrections for several comparisons.

The forward implication uses the simple coroot basis of the integral
coroot lattice. On a cycle of simple coroots the difference has sum zero.
Choose a common representative and add the values along the forward
path to it. Two lengths ending at that representative differ by a
multiple of the minimal period, so give the same sum. Starting one step
later subtracts the initial value. These path sums therefore prescribe
$t$ on the simple coroots. The basis and the divisibility of the complex
units extend it to the entire cocharacter lattice by Baer's criterion.
The remaining difference vanishes on the basis, hence on the whole
coroot lattice. The reverse implication evaluates on the fixed orbit
sums, where both corrections vanish.
