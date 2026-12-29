# Changing representatives in a pure family

For each index \(i\) of a [pure family](PureFamily.md), choose a geometric
point \(t_i\) of the simply connected group of the reference component.
Replace its cocycle \(p_i\) by
\[
   p'_i(\sigma)=t_i p_i(\sigma)\sigma(t_i)^{-1}.
\]
The orbit map of each geometric point is locally constant by
[`InnerFormCochain.isLocallyConstant_smul`](../../TwistedElliptic/InnerFormCochain.md).
The cocycle identity for the new values follows by cancellation.

`adjustChart` retains the whole component and conjugates the coordinate
maps on the cover and on the ambient group by \(t_i\) and its projection.
The lift and transition formulas follow from the original ones by
multiplication in the groups of test points.

`adjust_equivalent` shows that the new [frame](../Frame.md) belongs to
the original frame class. In the chart \(s_i\) on the simply connected
group the change for the ordered pair \(i,j\) is
\(g_{ij}=s_i^{-1}(t_i^{-1}t_j)\). Applying the new ambient chart to both
sides of the comparison identity gives conjugation by the projection of
\(g_{ij}\). For the cochains the original chart satisfies
\(s_i(\sigma x)=p_i(\sigma)\sigma(s_i(x))p_i(\sigma)^{-1}\).
Substitution into the new relative cochain gives
\[
   u'_{ij}(\sigma)=g_{ij}u_{ij}(\sigma)\sigma(g_{ij})^{-1}.
\]
These are precisely the two equations in `Frame.Equivalent`. Thus
one can choose different representatives at different places when
checking the compatibility in a localization.
