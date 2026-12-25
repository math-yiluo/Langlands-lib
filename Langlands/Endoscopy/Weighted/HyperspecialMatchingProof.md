# Proof of the rational matching parametrization on the hyperspecial coset

`Unramified.hyperspecialMatching` proves
`Unramified.HyperspecialMatchingStatement`, the parametrization and
multiplicity count of Waldspurger, *A propos du lemme fondamental pondéré
tordu*, §5.4, pp. 152–153, as formulated in
[the statement page](HyperspecialMatching.md). It applies the conditional
theorem `Unramified.hyperspecialMatching_of` to three proved statements:

* `hyperspecialClassSupport : HyperspecialClassSupportStatement`, the
  rational Levi chart and the support argument (1) of p. 153;
* `geometricTwistCentralizerStatement_holds : GeometricTwistCentralizerStatement`,
  the geometric centralizers of the members of the family;
* `survivingClassLabels : SurvivingClassLabelsStatement`, the passage to
  rational labels and the count \(d_k m_k = h\).

The proof of `hyperspecialMatching_of` assembles these with
`descentStableClassStatement_holds` and `hyperspecialTwistIndex`. Notation
follows the statement page: \(j\) is the inclusion of rational in geometric
points, \(\eta\) is `T.base`, \(o\) is `T.origin`, \(N\) and \(I\) are `T.N`
and `T.I`, and \(\delta_0=\exp(Z_0)\eta\). The conjugation `B.conj x p` is
\(x^{-1}px\), so `B.conj y⁻¹ η` is \(y\eta y^{-1}\).

## Auxiliary lemmas

The namespace `Unramified.HyperspecialMatching` contains the following
lemmas.

* `rational_map`: \(j\) is injective with image the Galois-fixed geometric
  points. This uses `GaloisPoint.extend_injective` and
  `GaloisPoint.mem_range_extend_iff_algebraic`.
* `mem_coset_iff`: if Galois acts compatibly with left translation and
  fixes \(o\), then the coset \(j(G(F))\,o\) is exactly the set of
  Galois-fixed points of the twisted space. Hence \(\eta\) is fixed, since
  `T.rational` puts it in the coset. Every member of the rational
  geometric class of \(\delta_0\) lies in the coset.
* `isotropy_le`: \(I\subset Z_G(\eta)\). The fixed centre stabilizes
  \(\eta\) by `TwistedSpace.mem_centralizer_iff_ad_eq`, and \(N\) does by
  `IsConnectedFixed.comp_eq` for the neutral component.
* `normal`: \(N\) is normal in \(I\), because the centre normalizes it.
* `relIndex_ne_zero`: \([I:N]\) is finite, by `twistCentralLifts`.
* `center_smul`: central geometric points act trivially on the geometric
  Lie algebra. This is `GeometricLie.center_smul` over the separable
  closure, which is algebraically closed in characteristic zero.
* `conj_iff_of_chart`: suppose a map from a set \(C\) of one twisted space
  to another is injective on \(C\), and \(C\) is stable under
  conjugation by the images of a group whose action the map intertwines.
  Then the map preserves and reflects the equations
  \(\mathrm{conj}(g)x=x'\) between members of \(C\).
* `exists_reps`: a choice of one vector in each orbit of a subgroup meeting
  a given set.
* `conj_mem_centralizer`, `conj_inv_conj` and `right_eq_left` are identities
  in a twisted space. If \(c\) centralizes \(p\), then \(ycy^{-1}\)
  centralizes \(ypy^{-1}\), and the two translations of \(p\) by \(c\)
  agree.

## The geometric family

For a choice \(S\) of representatives, `descentStableClassStatement_holds`
is applied with the full group of geometric points as the ambient
subgroup, \(C\) the fixed centre of \(\mathrm{ad}\,\eta\), and the
subgroups \(N\subset I=C N\). The Galois-fixedness of \(\eta\) comes from
`mem_coset_iff`, and the trivial action of \(C\) on the Lie algebra comes
from `center_smul`. The regularity hypothesis \(Z_G(\delta_0)\subset I\)
is the given one. The result has three parts. First, the pairs
\((i,Z)\) with \(Z\in S(i)\) form a `DescentFamily` with members
\(\phi(i,Z)=\exp(Z)\,t_i\eta t_i^{-1}\). Its subgroups are images of
rational points, since the comap and map of the full group along \(j\) is
\(j(G(F))\). Second, every \(\phi(i,Z)\) lies in the rational geometric
class of \(\delta_0\). Third, every member of that class is
\(j(G(F))\)-conjugate to some \(\phi(i,Z)\). A choice \(S\) exists by
`exists_reps`, applied to the rational points of \(t_iNt_i^{-1}\) acting
on the transported orbit.

## The rational Levi chart

`hyperspecialClassSupport` applied to the given `RationalLevi` \(L\) gives
two facts. The coset \(j(G(F))\,o\) is stable under conjugation by
\(j(G(F))\), and \(L\) carries this conjugation to conjugation by
\(L.f(g)\) in the ambient space. Since \(L\) is injective on the coset,
`conj_iff_of_chart` turns conjugacy of two coset members by \(j(g)\) into
conjugacy of their images by \(L.f(g)\), and back. Moreover \(L.f(g)\)
lies in `P.M` by `L.image`. Together with the description of `P.locus r`
as the image of the rational geometric class of \(\delta_0\), this shows
that each \(\psi(i,Z)=L(\phi(i,Z))\) lies in the locus. It also shows that
every point of the locus is `P.M`-conjugate to some \(\psi(i,Z)\).

## Support

Let \(y\) be a twist and \(Z\) a Galois-fixed vector in \(y(N Z_0)\),
say \(y^{-1}Z=nZ_0\) with \(n\in N\). Suppose some ambient conjugate of
\(L(\exp(Z)\,y\eta y^{-1})\) lies in `P.R.coset`. Then the twist \(y\)
survives, by the following argument.

The vector \(Z\) lies in \(V\) because \(V\) is stable under the action.
By Galois-equivariance of the exponential, \(\exp Z\) is Galois-fixed, so
\(\exp Z=j(u)\) for a rational \(u\). The conjugation identity gives
\(\exp Z=y\,(n\exp(Z_0)n^{-1})\,y^{-1}\), and
\(n\exp(Z_0)n^{-1}\in N\subset I\subset Z_G(\eta)\). Hence \(\exp Z\)
centralizes \(\xi=y\eta y^{-1}\). By `transportedTwist`, \(\xi\) lies in
the rational coset, so \(L\) commutes with the translations by \(u\) at
\(\xi\). Then \(L(\phi)=L.f(u)\cdot L(\xi)\), and the left and right
translates of \(L(\xi)\) by \(L.f(u)\) agree. The order condition on the
realization of \(L(\xi)\) is the hypothesis on twists. The element
\(L.f(u)\) is topologically unipotent by the hypothesis on rational
elements of \(\exp V\). These give a twisted Jordan decomposition of
\(L(\phi)\), and the Jordan support clause of
`hyperspecialClassSupport` yields survival.

## The conclusions

* Finiteness of the surviving twists is the first part of
  `hyperspecialTwistIndex`.
* Suppose \(\eta\) lies in `T.unit`. The identity lies in the twist locus,
  so the covering property of `t` gives a rational \(g\), an index \(y\)
  and \(a\in I\) with \(g\,t_y=a^{-1}\). The conjugate of \(\eta\) by
  \(g\,t_y\) is \(a^{-1}\eta a=\eta\), because \(a\in I\subset Z_G(\eta)\).
  Hence \(y\) survives, witnessed by \(g\).
* Suppose no twist survives, and let \(\delta\) in the locus have an
  ambient conjugate \(g^{-1}\delta g\) in the hyperspecial coset. Choose
  any family of representatives, and \(x\in\) `P.M` with
  \(x^{-1}\delta x=\psi(i,Z)\). Then the conjugate of \(\psi(i,Z)\) by
  \(x^{-1}g\) is \(g^{-1}\delta g\). The support argument then produces a
  surviving twist, a contradiction.
* Fix a family of representatives. The geometric family, the locus
  property, the covering property and the support property were shown
  above. If some twist survives, `survivingClassLabels` gives the labels,
  the conjugating elements and the counts. Its hypotheses are, in order:
  the injectivity of \(j\) from `rational_map`, `L.injective` and
  `L.image`; the geometric family; the conjugation equivalence from the
  chart; the locus and covering properties; support; the connected
  centralizer identity below; and, from `hyperspecialTwistIndex`,
  finiteness of the surviving twists together with the equality of
  \([I_y:N_y]\) with their number at every surviving \(y\).

The remaining hypothesis of `survivingClassLabels` concerns the connected
centralizer. Suppose \(g\in\) `P.M` carries the representative
\((P.sums\ r).\delta_k\) to \(\psi(p)\). The hypothesis on labels gives a
coset point \(\delta\) with \(L(\delta)=(P.sums\ r).\delta_k\) and a
subgroup \(C_g\) that is a geometric torus part of \(Z_G(\delta)\). This
subgroup gives `(P.sums r).connected k` as the image under \(L.f\) of its
rational points. Write \(g=L.f(g')\). The chart turns the ambient
conjugacy into \(j(g')^{-1}\delta\,j(g')=\phi(p)\). The uniqueness clause
of `geometricTwistCentralizerStatement_holds`, at the twist and vector of
\(p\), gives
\[
 j(g')^{-1}C_g\,j(g')=Z_G(\phi(p))\cap t_yNt_y^{-1}.
\]
Comparing elements through \(j\), \(L.f\) and the chart, the transport of
`(P.sums r).connected k` by \(g\) equals
\(Z(\psi(p))\cap L.f(N_y)\), with \(N_y\) the rational points of
\(t_yNt_y^{-1}\). This is the required identity.

The main theorem `hyperspecialMatching_of` is elaborated with
`maxHeartbeats` raised to 2000000. Its single tactic proof shares one
heartbeat budget across all these steps.
