# Incidence via the torus of the norm chart

The conditional statement `PrincipalCuts.NormIncidenceStatement` isolates a
geometric comparison needed in the central translation argument of Xu,
*On the cuspidal support of discrete series for p-adic quasisplit* $Sp(N)$ *and*
$SO(N)$, Appendix C. The set of labels is abstract so it can include the
relevant Weyl labels of Xu, *On Mœglin's parametrization of Arthur packets for
$p$-adic quasisplit* $Sp(N)$ *and* $SO(N)$, Appendix A, Proposition A.4 and
the discussion following it. The criterion itself is derived from the Library's
notions of norm and chamber incidence.

`OrbitModel` identifies an ambient group with rational points by a group
isomorphism preserving twisted conjugation. Given two such models, a row is
`OverNorm` at a strongly regular rational target $\delta$ if each source
representative is related to $\delta$ by the norm datum and each target
representative is geometrically conjugate to $\delta$. Neither list is required
to exhaust a fiber. The source list may be empty.

Let $S$ be a geometric chamber for the twisted source Levi and $T_i$ geometric
chambers for the ordinary target Levis in the sense of `LeviCoordinates`.
Write $E_S$ and $E_{T_i}$ for geometric conjugacy into their respective images.
Suppose that no geometric target point enters two distinct labels. On the two
tori of the chart let $p(t)=\mathrm{sourceT}(t)e$ and
$q(t)=\mathrm{targetT}(\xi(t))e'$. The condition `NormChambers` is
\[
 E_S(p(t)) \quad\Longleftrightarrow\quad \exists i,\ E_{T_i}(q(t))
\]
whenever $q(t)$ has a strongly regular rational representative in its geometric
conjugacy class.

Under these assumptions, `Row.Incidence` holds for the pullbacks of the
images of the rational parts of the chambers. A single optional label describes
all intersections. If present, each source class meets the source locus and
each target class meets exactly the selected target locus. If absent, no such
intersection occurs. The condition on the pinned tori and the separation of
the geometric target chambers still need verification in any application.
