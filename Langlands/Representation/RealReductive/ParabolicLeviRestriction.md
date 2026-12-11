# Restricting a parabolic pair to a zero Levi

Let \(P\) and \(S\) be parabolic pairs with \(\mathfrak a_P\subseteq\mathfrak a_S\).
`ParabolicPair.zeroLeviParabolic` projects \(\mathfrak a_S\) and the regular
element of \(S\) along \(\mathfrak a_P\) to define a parabolic pair \(Q\)
in the zero Levi of \(P\). The split part of \(Q\) is
\(\mathfrak a_S\cap\ker(\operatorname{proj}_{\mathfrak a_P})\).
Refining \(P\) by \(Q\) recovers \(\mathfrak a_S\), and the split rank of
\(Q\) is the difference of the original split ranks.

If the regular element of \(P\) belongs to the closed positive chamber
for \(S\), `refinement_zeroLeviParabolic_nilradical` also recovers the
nilradical of \(S\). A positive root of \(S\) either has positive value
on the outer regular element or vanishes on all of \(\mathfrak a_P\).
In the latter case its value on the projected inner regular element
equals its positive value on the regular element of \(S\). Thus the
regular element of the refinement lies in the same open chamber as
that of \(S\), which identifies their positive adjoint eigenspaces.

This split-component calculation formalizes the refinement of parabolic
pairs used for the inverse Cayley transforms in Shelstad,
*Orbital Integrals, Endoscopic Groups and L-Indistinguishability for
Real Groups* (1983), §3.7.
