# Simultaneous real transfer for all auxiliary characters

Fix a nonsplit real quadratic algebra $E$ with norm-one torus $T$ and
Hilbert map $h(y)=y/\bar y$. Use the elliptic datum of Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, and the
auxiliary comparison of *Covers of reductive groups and functoriality*,
Proposition 4.5.1 and Remark 4.5.2. The simultaneous image calculation below
combines the explicit comparison with the ordinary real transfer theorem.

Fix the character frequency, pinning scale and Haar measures on the group
and torus. Let $f_0$ be a smooth compactly supported group test, $G$ a smooth
genuine test on the root cover, and $A_\rho$ a smooth auxiliary test for
each continuous character $\rho:E^\times\to\mathbb C^\times$.
`exists_realComparison_fixed_regular_iff` gives a single smooth compactly
supported group test with these genuine and auxiliary transfers and the
same regular stable integrals as $f_0$ exactly under the two conditions
$$
 G(p^{-1})=G(p),\qquad
 A_\rho(y)=G(p)\mu_\rho(y,p)\quad\text{whenever }h(y)=\operatorname{pr}(p).
$$
Here $\mu_\rho$ denotes `auxiliaryMu` on the pullback. The fixed integrals
include all regular elliptic stable sums and regular split orbital integrals
in `SameRealRegularIntegrals`.

`realAuxiliaryFamily` applies the smooth comparison simultaneously for all
continuous characters, using `auxiliaryCharacter_smooth` at each index.
Its values satisfy the second identity, and evaluating that identity on
`auxiliarySection` determines all the $A_\rho$. Recover an ordinary test $g$
from $G$ by restriction to the positive sheet. `realComparison_eq_iff`
reduces simultaneous transfer to `AllRealTransfers` for $g$ and the stated
family equality. Indeed, the genuine lift is invertible and each auxiliary
transfer is obtained by composing the genuine transfer with the comparison.

With the regular stable integrals fixed, `realComparison_orbits_iff` can
replace `AllRealTransfers` by `PrescribesRealOrbits`. This specifies both
rational orbital integrals at each regular point from $g$ and the stable sum
of $f_0$. By `exists_prescribesRealOrbits_iff` such a group test exists
precisely when $g$ is invariant under inversion. The smooth genuine lift
carries this condition to inversion invariance of $G$.
