# Fixed points of a finite group and maximal split tori of its fixed-point group

`Langlands.Geometry.Building.ThetaFixedPointTorusStatement.{u}` states
that every point of the reduced building of \(H\) fixed by \(\Theta\) is
fixed by the bounded part of a maximal split torus of
\(G = (H^\Theta)^0\). The module states this proposition and does not
prove it.

## Setting

\(F\) is a nonarchimedean local field and \(K = F^{\mathrm{ur}}\). \(H\)
is a connected reductive \(K\)-group, and \(\Theta\) is a finite group
of order prime to the residue characteristic acting on \(H\) by
\(\theta\). \(c : C \to H\) represents \(H^\Theta\)
(`IsFixedPointRepresentation`). \(j : G \to C\) is an open immersion
from a connected reductive group \(G\), and \(G(K)\) acts on the reduced
building through \(\varphi = j \gg c\). `BH` is building data of \(H\)
over \(K\). \(\rho\) is an action of \(\Theta\) on the reduced building
\(B(H)\) by chart isomorphisms along \(\theta\)
(`IsThetaBuildingAction`). \(i : S \to G\) is a maximal split torus
(`IsMaximalSplitTorus`). \(S(K)^1\) is the bounded part of \(S(K)\), the
points on which every character has valuation zero
(`characterValuationKernel`).

Unlike `ThetaFixedApartmentStatement`, this statement does not assume
that the split central tori of \(G\) are central in \(H\).

## Statement

For every point \(y\) of \(B(H)\) fixed by every \(\rho(t)\), there is
\(g \in G(K)\) such that \(\varphi(g\, i(s)\, g^{-1})\) fixes \(y\) for
every \(s \in S(K)^1\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 12.2.4, printed pp. 441–443 (PDF pp. 472–474), and
Proposition 12.3.1(2) with its proof, printed pp. 443–444
(PDF pp. 474–475). These precede the reduction of §12.3.2.

- Proposition 12.2.4 starts from a \(\Theta\)-stable bounded subset
  \(\Omega\) of an apartment and the connected Bruhat–Tits group scheme
  of \(\Omega\). It constructs closed \(O\)-tori
  \(\mathcal S \subset \mathcal T\) in that group scheme. The generic
  fibre of \(\mathcal T\) is a maximal split torus
  of \(H\) whose apartment contains \(\Omega\). \(\mathcal S\) is stable
  under \(\Theta\), and its special fibre maps onto the central torus of the
  maximal reductive quotient of the special fibre.
- Proposition 12.3.1(2) applies this to a maximal facet through a
  \(\Theta\)-fixed point. For \(\Theta\)-fixed points \(x\) and \(y\)
  it gives a maximal split torus \(S_G\) of \(G\), the maximal subtorus
  of the generic fibre of \(\mathcal S\) contained in \(G\). It also gives a maximal split torus
  \(T\) of \(H\) containing \(S_G\) whose apartment contains \(x\)
  and \(y\).

The bounded part \(S_G(O)\) of \(S_G(K)\) lies in that of \(T(K)\), which
fixes the apartment of \(T\) pointwise. Maximal split tori of \(G\) are
conjugate under \(G(K)\), so \(S_G = g S g^{-1}\) for some
\(g \in G(K)\). This gives the statement, which is a derived formulation
for the reduced building. A \(\Theta\)-fixed point of the reduced
building lifts to a \(\Theta\)-fixed point of the enlarged building, and
bounded subgroups act trivially on the central factor.
