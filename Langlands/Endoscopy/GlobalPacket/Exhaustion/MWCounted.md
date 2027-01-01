# Counted packets and the endoscopic trace at common levels

`MWInduction.counted` combines the [simultaneous coefficient argument](MWCoefficients.md)
with the [counted trace](CountedTrace.md). The spectral source is
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.9 (1), p. 1218, X.8.1, p. 1241, and X.8.5, p. 1247.
The comparison at a global parameter with selected packet copies is a
derived consequence under the additional Hecke and packet hypotheses.

## A formula for the correction

Fix an ambient test $f$ and a matching family $V$ of symmetric
representatives for the Hecke system. For every sufficiently large finite
set $L$ of finite places, the test is a unit off $L$ in the adelic chart,
$L$ contains the prescribed and ramified places, and there exists a family
$g$ matching the chart test on the active endoscopic data. Take **any**
such $g$ and **any** parameter $\psi$. Write $e_a$ for the
[transferred shell terms](MWParameterShell.md) at $(L,g,\psi)$ and $p_i$
for `FamilyTrace.term` at $(\psi,V)$, indexed by simple sites and copies.
Then `MWPacketTrace` gives convergence of both sums. The first sums to the
original spectral trace restricted to $\psi$. Moreover

$$
 \mathrm{LevelCorrections.Value}(U,Y,Q,V,L,\psi,z)
 \quad\Longleftrightarrow\quad
 \operatorname{HasSum}\bigl(p,\ (\textstyle\sum_a e_a)-z\bigr)
 \quad\Longleftrightarrow\quad z=\sum_a e_a-\sum_i p_i.
$$

Here $V$ and $g$ have different roles and can be chosen independently
subject to matching the same $f$ in their respective spaces. The threshold
can depend on $f,V$. The [correction](LevelCorrections.md) includes the
terms outside the simple sites and the remainders and proper terms at
simple sites.

`MWRecovery.packetTrace` intersects the eventual outside-unit condition
from `adelicUnitTest` with the levels furnished by `ParameterTrace`.
Choose matches on the active indices by transfer, using any eventual
transfer test to fill an inactive index. For arbitrary matches apply
`MWRecovery.shell` to the level representative. The correction supplied
by `ParameterTrace` proves summability of the copy series. Substitute the
shell sum, then use uniqueness of the packet sum and cancellation in
$\mathbb C$ to identify the correction.

## One choice of counted actions

`MWInduction.counted` uses `MWInduction.comparison`, retaining `MWRecovery`
and `U.Conclusion`. At every admissible level any `MWTransfer` with lower
stability gives [the simultaneous class and trace comparisons](MWMatching.md)
for the same Hecke comparison. The packet argument applies `countedTrace`
with triplet descent, the original induction and separation, and the given
spectral label data. It retains `AtParameters`, `Single` and the slice
identities on one expansion. Given lower ranks, frames, local models and
principal places, `MWCountedAtSites` retains the site decompositions,
common fibres and existence of principal matchings. Under `RangeInputs`
for a choice of matchings, sources and packets, keep the actions from
`CountedAtSites` and apply `MWRecovery.packetTrace` to their `ParameterTrace`.
Thus the site counts and both trace formulas use identical actions.
The argument leaves the induction, label, site and range hypotheses
explicit. It does not construct a geometric transfer from spectral data.
