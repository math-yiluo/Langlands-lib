# Smoothing families at a complex place

`IsScaledPowerFamily m f a` records a positive real number $a$, continuity and
compact support of $f_0$, the symmetry $f_0(x^{-1})=\overline{f_0(x)}$ and

$$f_0^{*_{m}(j+1)} = a^j f_j \qquad (j\ge 0),$$

where the left side uses `positiveConvolutionPower`. For Haar measure on a
second countable locally compact Hausdorff group, `IsScaledPowerFamily.convolution`
deduces $f_i *_m f_j=a f_{i+j+1}$ by multiplying the two power identities
and cancelling the nonzero $a^{i+j}$.

At a complex place, `linearPower_scaled` and `coverPower_scaled` prove this
condition for the two families of `KPArchComplexPowerMatch`, with separate
positive constants, each uniform in the cutoff radius. For the linear side
one uses `exists_power_scale` from `KPArchComplexConvolution` with the
coordinate isomorphism and trivial character. For the cover side one uses
the proper surjection `project` and `phase`. If the pushed forward cover Haar
measure is $a$ times the matrix group Haar measure, the scale in the family is
$a n^r$ because `coverPower` includes the factor $(n^r)^{-j}$.

The symmetry follows from inversion invariance and reality of the two radial
cutoffs, and on the cover also from the character taking values among the
$n$th roots of unity. `cover_topology` supplies the topological assumptions
on the cover. Its local charts give local compactness. Properness gives a
countable compact cover by inverse images, so a countable subcover of the
second countable local charts suffices. The separation argument uses
`t2Space_of_group_local_homeomorph`.
