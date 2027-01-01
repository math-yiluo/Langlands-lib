# The local ratios in an induced volume

`LeviPlaceVolumeStatement` applies the product formulas for orbital images
and parabolic measures to `LeviInduction.PlaceIntegral`. This is a derived
measure comparison for the induction of orbital integrals in Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–22, (1.4),
(1.6) and (1.7). Both the rectangle formula and the volume comparison
assume `HaarOrbitProductStatement`, `ParabolicMeasureProductStatement`
and `UnipotentRadicalCellsStatement`.

The third input is required in its full generality over number fields and
parabolics. For translates of a rational unipotent element by the radical
it asserts membership in the height domain and local unipotence. Under its
representative hypothesis it also gives almost-everywhere coverage by
finitely many conjugacy classes with open radical intersections for the
specified invariant measures. This input enters the compact Haar
normalization through `D.integration.factors`.

Fix a source component and a point $x$ in its central height group. Assume
that $x$ and its Levi image are strongly regular at each place. Take source
and target quotient measures $m,n$ and local quotient measures $l_s,k_s$
with the corresponding global and local Weil normalizations for Haar
families $P,Q$. Use the equality of the two finite sets of places to read
$l_s$ at the place indexed by $s$ on the target.

Let $j_s$ be the localized Levi inclusion. Transport the radical element
$u$ and the compact element $k$ from the completions to the prescribed
ambient component. The function `localOrbit` is then

$$
((a,u),k)\longmapsto k^{-1}(j_s(a)u)k.
$$

Write $\omega_s$ for `localMeasure` applied to the orbital image of $l_s$.
This is the pushforward along `localOrbit` after adjoining the stated
radical Haar measure and compact probability Haar. Write $\nu_s$ for the
orbital image of $k_s$. The global parabolic measure formed from $m$ and
the same integration data has mass $\prod_s\omega_s(B_s)$ on the inverse
image of each measurable rectangle $\prod_s B_s$ under the inclusion of
the target height group.

With $\Delta$ the action modulus on the radical, `InducedVolume` at $q$
is equivalent to the existence of a unique family $c_s>0$ satisfying

$$
\omega_s=c_s\nu_s,\qquad q=\sqrt{\Delta(j(x))}\prod_s c_s.
$$

The modulus is the one for the global height group. The result leaves
the numerical calculation of the local ratios open.
