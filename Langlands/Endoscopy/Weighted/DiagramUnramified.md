# An unramified diagram with identity final conjugator

In *A propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152,
Waldspurger cites [9], Lemma 5.7(ii), to choose the diagram of §5.2,
p. 147. In the 15 May 2006 manuscript of *L’endoscopie tordue n’est pas
si tordue* this diagram lemma is **§5.9(ii), pp. 69–70**. References to
5.7(ii) for the diagram construction use the numbering cited in the
weighted paper. The manuscript gives the diagram conditions in §3.2,
p. 26, and defines unramified diagrams in §4.6, p. 50.

`DiagramUnramifiedStatement` works in the chart of §4.4, p. 49. The
ambient and endoscopic groups of `DiagramReference` play the roles of
\(M,M'\) in the weighted application. The hypotheses specify the integral
reference tori, geometric quotient and Weyl comparison, a central unramified
cocycle with values of order prime to \(p\), and a `DiagramOrigin` giving
the twisted space, its geometric origin and a rational integral origin.
The ambient group satisfies `WaldspurgerGroupBound`. Its reference torus
has a fixed regular geometric cocharacter. The input \(\epsilon\) is a
prime-to-\(p\) unramified unit satisfying the endoscopic Galois equation.

The four constructions in `DiagramUnramified` refer to the same points,
subgroups and models.

* [`pair`](DiagramUnramifiedTori.md) gives \(T^\flat=B\) in
  \(H_\epsilon\), \(T_0=T^\diamond=S\), the integral unramified
  conjugators \(h,g_0\) on the covers and the rational quotient
  \(\pi:S\to B\). The map from \(T^\diamond\) to \(T_0\) is the
  identity, so \(g_1=1\). `intertwine` identifies the two actions on
  the tori under conjugation by \(g_0\).
* [`coordinate`](DiagramTorsionCoordinate.md) gives the lift \(\rho\)
  on \(S\) and its conjugate \(\nu\) on the reference torus. Both are
  unramified units of order prime to \(p\), and
  \(\xi(\nu)=\operatorname{Int}(h)(\epsilon)\) in torus coordinates.
* [`point`](DiagramTwistedPoint.md) gives the rational hyperspecial
  point \(\eta=\rho\delta\), where \(\delta\) is the geometric origin.
  It records prime-to-\(p\) order in the semidirect product, the equality
  \(\operatorname{Int}(g_0)(\eta)=\nu\delta\), and the connected
  centralizer \(G_\eta\) with its intersected model.
* [`torus`](DiagramFixedSubtorus.md) gives the maximal torus
  \(T^\natural=(S^\beta)^\circ\) of \(G_\eta\), with centralizer \(S\)
  in \(G\). Its model realizes intersection in all three groups.

The fixed regular direction transports from the reference torus because
\(g_0\) maps into the neutral fixed group of the reference automorphism.
This supplies the hypothesis of the last construction even though the
automorphism on the ambient group is now conjugation by \(\eta\).
This file states the combined existence result for the specified reference
data. It does not construct those data from a dual endoscopic datum.
