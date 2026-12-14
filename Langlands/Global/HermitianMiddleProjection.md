# Absolute continuity of the finite middle projection

`finiteFrameMiddle` takes a finite triple $(x,y,z)$ to $y$.
For a normalized family over a rational division algebra with involution
of the second kind and invertible line coefficient,
`IsNormalizedFrameFamily.absolutelyContinuous_middle` proves that at
every rational level the image of the finite fiber measure under this
projection is absolutely continuous with respect to additive Haar measure.
The statement concerns null sets and requires no bound on the total mass
of the image measure.

To reduce to compact sets, `exists_compact_open_frame_subgroup` starts
with a completed integral lattice. For any element $x$ of the finite
algebra, the integral finite adeles acting on $x$ give a compact additive
subgroup containing $x$. Adding it to the lattice gives a compact open
subgroup. These compact open subgroups, allowing all such subgroups, form
a directed cover since sums preserve compactness and openness. Inner
regularity therefore reduces the proof to $U\times K\times U$ with $U$
a compact open subgroup and $K\subseteq U$ compact and Haar-null.

By product Haar uniqueness, the corresponding middle restriction is null
for `frameHaar`. Every coefficient of a test with that finite restriction
vanishes, including its unweighted integral. Apply
`IsNormalizedFrameFamily.kernelLimit` at constant mass one,
`hasCompactOpenPhaseSums` and `IsFrameKernelLimit.integral_middle` to
conclude that its integral against the sum of the fiber products vanishes.
At a chosen level take a nonnegative smooth compactly supported real test
equal to one at the chart point with parameters $(0,0,1)$. The positive
set of the test has positive real chart measure by continuity and Haar
positivity. Its product with the finite box is null for the sum, hence
also for each summand. The product formula forces the finite box to have
measure zero at the chosen level.
