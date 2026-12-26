# Parabolic integration on the original components

The induction of distributions and the central height convention in Arthur, *A stable trace formula I*, §1, pp. 13–14 and §2, pp. 30–34, lead to the parabolic integration data used for the unipotent expansion. This module constructs the data once for each component of a Levi induction. Different unipotent representatives on the same component use the same subgroups and measures.

`LeviInduction.Integration` chooses a rational parabolic for the specified embedding, a compact subgroup with $G=PK$ on the target height group and a Haar measure $du$ of the radical intersection. `dk` is Haar measure normalized on the entire compact group. `factors` takes `UnipotentRadicalCellsStatement` as input for the containment of the radical. It uses the closed subgroups, continuous Levi projection and semidirect decomposition, the intrinsic unimodularity results for the Levi and radical intersections, and right invariance of Haar measure on the target. The target Haar measure can be chosen arbitrarily here. The scale of $du$ enters the constant term and is retained.

`inclusion` embeds the source height domain into the full Levi inside the target height domain. Write $e$ for this map and $\delta$ for the Haar modulus of conjugation on the radical. `value` is
\[
 \delta(e(a))^{1/2}\int_U\int_K f(k^{-1} e(a) u k)\,dk\,du.
\]
For a test $f$ on the target and a source component, assume there is a test $g$ in the prescribed constant term relation with $f$ whose restriction to that component has this value for every $a$. The module does not derive this analytic identity or existence of the Iwasawa compact subgroup.

`parabolic` applies the comparison of the two Levi height groups. `model` uses the radical image comparison in the original coefficient coordinates. `integralFormula` combines the assumed component identity with the proved total mass of $dk$. Finally `RawFamilies.parabolics` specializes the same component construction at the representatives of the fixed raw series. It supplies the `Parabolics` argument of `RawFamilies.original` for the given Levi data, order, representatives and raw lift input.
