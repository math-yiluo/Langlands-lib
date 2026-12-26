# The two rational tori of an unramified diagram

`DiagramUnramifiedToriStatement` isolates the construction up to equation (2)
in the proof of Waldspurger, *L’endoscopie tordue n’est pas si tordue*,
15 May 2006 manuscript, §5.9(ii), pp. 69–70. The weighted paper cites
this lemma as [9], 5.7(ii). See also the diagram conditions in §3.2,
p. 26, the integrality convention in §4.6, p. 50, and *À propos du lemme
fondamental pondéré tordu*, §5.2, p. 147. For the application inside the
Levi, the groups denoted by \(G,H\) here play the roles of \(M,M'\).

Let \(F\) be a nonarchimedean local field of characteristic zero and let
\(K\) be its separable closure. `DiagramReference F` specifies connected
reductive groups with reductive models, an automorphism \(\theta\) of
\(G\), the simply connected derived covers \(C\) of the neutral fixed
group and \(H_{\rm SC}\) of \(H\), and a reductive model of \(C\) mapping
to the model of \(G\). The maximal tori \(R,T,U\) of \(C,G,H\) have
intersected models. On \(T\), the action of \(\theta\) is \(\alpha\).
The geometric morphism \(\xi:T_K\to U_K\) commutes with inertia and is
surjective on geometric points with kernel \((1-\alpha)T(K)\).
The two Weyl comparisons in [`DiagramWeylComparison`](DiagramWeylCorrection.md)
are hypotheses on the reference tori. They are independent of \(\epsilon\).

Take an unramified integral point \(\epsilon\) of \(H\) of order prime to
the residue characteristic with \(\sigma(\epsilon)\epsilon^{-1}\) central
for every Galois element. `DiagramIntegralPair` gives the following data.

* Conjugation by \(\epsilon\) descends to an integral automorphism of
  prime-to-residue-characteristic order. Its connected fixed group \(E\)
  is reductive. A maximally split maximal torus \(B=T^\flat\) in \(E\)
  is maximal in \(H\) and contains a prime-to-residue-characteristic unit
  mapping to \(\epsilon\). The models of \(E\) and \(B\) satisfy
  [`IsIntersectedModel`](UnramifiedTwistComparison.md) in \(H\), as does
  the model of \(B\) in \(E\).
* A reductive model of \(H_{\rm SC}\) has the indicated inverse images
  of the integral subgroups, restricting to unramified points in the
  geometric formula. An integral unramified \(h\) on this cover induces
  \(d:B_K\simeq U_K\) by conjugation.
* There is a \(\theta\)-stable maximal torus \(S=T_0\) in \(G\) with an
  intersected model. An unramified integral \(g_0\) in \(C\) with integral
  image in \(G\) gives \(c:S_K\simeq T_K\) by conjugation. Both \(B\)
  and \(S\) split over the maximal unramified extension.
* The morphism \(\pi:S\to B\) over \(F\) has base change
  \(d^{-1}\circ\xi\circ c\). On geometric points it is surjective with
  kernel \((1-\beta)S(K)\), where \(\beta\) is the restriction of
  \(\theta\) to \(S\).

This is the torus part of the construction with the further transporter
\(g_1=1\). The lift to a twisted torsion point uses the Galois equation
of [`DiagramTorsionLiftStatement`](DiagramTorsionLift.md).
