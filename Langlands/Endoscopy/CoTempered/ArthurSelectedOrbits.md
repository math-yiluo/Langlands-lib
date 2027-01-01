# Compact orbits on selected regular models

`ArthurSelectedOrbitsStatement` is an internal reduction for the regular
operator comparisons in the application of AGIKMS §6.2. Fix one selection
$C$ of packet splittings and one family $Z$ of regular lines on the charts
in range. Then
$$
 \operatorname{CalibratedMerges}(C,Z)\ \land\ \operatorname{CalibratedCuts}(C,Z)
 \quad\Longrightarrow\quad
 \operatorname{ChosenRegularMerge}(C,Z)\ \land\ \operatorname{ChosenGeometry}(C,Z).
$$

For each selected model with at least two blocks, the first test uses a
merged general linear induction, with the same closed parabolic, local
compactness, nonarchimedean topology and outside-first row condition as in
`ChosenRegularMerge`. The moving group in `Presentation.CalibratedMerge`
is the merged general linear group. The inert group is the residual group.
For each block-preserving permutation and packet occurrence, the inducing
equivalence intertwines the Levi actions and corrected extensions. A smooth
character accounts for covariance and is trivial on the indicated inverse
Weyl representative times the radical.

For each compatible selected cut, including a two-block cut, the second
test uses the stage coordinates, nesting, compact quotients, intermediate
summands and compatible inducing maps in `ArthurStage`. For every inner
reflection, `StageView.leviInsertion` uses the product already specified by
the stage view. The smaller classical group moves and the last general
linear block is inert. For the outer reflection the ambient group stays
fixed. Each intermediate occurrence uses its own inducing map.

Both moving factors use `CalibratedRestriction`. The hypotheses include
Hausdorff groups with second countable moving group, compatibility of
compact subgroups, parabolics, directions, corrected representatives,
Levi actions and extensions, and `LeviInsertion.Tests`. In particular the
ambient radical in the outer parabolic is the inverse image of the moving
radical with trivial inert coordinate. The compact open subgroups must
match under insertion and projection, with the invariant measures giving
their orbits the same finite nonzero mass. The outer comparison instead
requires `OrbitData` for the identity, including reflection and coverage
modulo the intersection, along with radical inclusion, stability and the
outer inducing compatibility. Each orbit test includes the compact subgroup
limit hypothesis on the source radical.

In all three cases `MultiplierTest` requires a nonempty overlap of the two
regular regions and an entire $b$ with $b(0)=1$ such that there
$c_1 F_1(z)=b(z)c_2 F_2(z)$ for the prescribed scalars and line factors.
These tests leave the construction and calibration of the tower, the
representation data and the analytic comparison as hypotheses. The
conclusion supplies the maps of Weyl quotients and measure comparisons
needed in the two regular comparisons.
