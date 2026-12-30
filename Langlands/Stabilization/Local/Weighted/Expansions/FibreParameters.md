# Restriction at a Levi datum and its ambient parameters

MW, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.9, pp. 342–343 uses the transfer diagram of III.2.5 twice. Page 342 restricts transferred tests at every ambient endoscopic parameter. Page 343 uses the dual formula for the transfer of a distribution on the endoscopic Levi.

`MatchedFibre` records the auxiliary inclusion, the geometric comparison of norm charts, the root and cohomology comparisons, and agreement of the absolute factors at one common pair if such pairs exist. `FibreParameters` requires this data for the Levi and each pair of corresponding ambient entries. It also takes the parameter bijection and matched center presentations used in the comparison of the coefficients. The two `AmbientTransfers` already include the transfers and matching data for their entries.

For geometrically inner source twists and restrictions along the given inclusions, `FibreParametersStatement` constructs stable restriction and pushforward maps independent of the stable integral rows. For every stable geometric distribution \(v\) on the smaller endoscopic Levi it gives
\[
 T_{M_H}^*(r_{M'}^*v)=\operatorname{res}_{M}^{*}(T_M^*v).
\]
For every ambient parameter \(j\) it gives
\[
 T_j(\operatorname{res}_G f)=r_j(T_{j_H}f).
\]
Finally, given the stable integral comparisons `AuxiliarySquare` on a chosen subset of the inputs, these maps yield `InnerParameters` for the same subset with the specified bijection. This last step separates the stable comparison of III.2.8 from the transfer identities.
