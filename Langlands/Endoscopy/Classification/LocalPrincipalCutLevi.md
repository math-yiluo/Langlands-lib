# A twisted Levi chart for each stable cut

`GLComparison.CutLeviStatement` asserts existence of the GL part of the
parabolic data in [LocalPrincipalTerms](LocalPrincipalTerms.md). Fix a GL
comparison $Y$ at $x$ whose target twist is involutive. For each cut $s$
fixed by reflection, there is a `Y.CutLevi s`. Its Levi group is identified
by a continuous group isomorphism with the block Levi of the cut. In the
coordinates given by `Y.target`, the inclusion is the block diagonal map
and the radical is the block upper unitriangular subgroup.

The chart includes a twist on the Levi, a normalized constant term with
the Iwasawa formula for the given ambient Haar measure, and admissibility
of the normalized Jacquet representation pulled back to this Levi. The
choice of auxiliary measures need not be unique. The statement gives no
identification of orbital rows or transfer factors.

This is an internal existence assertion for the twisted summands of Xu,
*On Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N)
and SO(N)*, Appendix A, (A.1). Its mathematical ingredients are the
stability of the block Levi and radical encoded by `TwistedAubert.Matches`,
Iwasawa decomposition with a compact factor, the normalized constant
term of Waldspurger, *La formule des traces locale tordue*, §5.4, and
preservation of admissibility under normalized Jacquet restriction.
