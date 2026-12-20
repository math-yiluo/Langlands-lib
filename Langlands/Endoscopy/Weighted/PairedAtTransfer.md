# Transfer for paired local measures at one parameter

`PairedAtTransferStatement` applies the paired comparison to the local integral
families of `PairedLocal`. The two fields have the same residue cardinality and
compatible label fields. The common residue characteristic must be strictly
larger than `pairedPrimeBound ψ`. Both data use the indicated Euclidean frame,
transported by `realPush ψ` on the second side.

Suppose the local measures and parameters are paired at $(p,r)$ in the first
field and at $(q,s)$ in the second. If $p$ and $q$ have a common stable label,
then so do $r$ and $s$, and $p$ is integral exactly when $q$ is. This part uses
only the character graph in `PairedPoint` and `PairedMatching`.

For the values, assume the two fields use the same induced diagram on each
side, all four families are unramified, and the weighted facet independence,
ordinary kernel and toral integrality statements hold in the indicated
universes. There is one positive real scalar taking both stable values from
the first field to the second. Consequently an equation with any complex
coefficient transfers in both directions. In particular this applies to the
nonstandard coefficient `ρ.coefficient M`.

The comparison derives from the ordinary comparisons at trivial character
throughout the stable recursion and from the common compact mass calculated
by `RegularFacet`. The paired normalization of `RegularLieTower` allows a
common change of measure in each field. The conclusion concerns the supplied
pairs of families at the indicated parameters. It imposes no condition on
how their measures are chosen at other parameters.
