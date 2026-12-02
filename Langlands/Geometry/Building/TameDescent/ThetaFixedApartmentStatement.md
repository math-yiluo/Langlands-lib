# The fixed apartment of a maximal split torus of the fixed-point group

`Langlands.Geometry.Building.ThetaFixedApartmentStatement.{u}` states
that the points of the reduced building of \(H\) fixed by \(\Theta\) and
by the bounded part of a maximal split torus \(S\) of
\(G = (H^\Theta)^0\) form an affine copy of the apartment of \(S\). The
copy is equivariant for the normalizer of \(S\). The module states this
proposition and does not prove it.

## Setting

The hypotheses are those of `FiniteGroupBuildingExistenceStatement`.
\(F\) is a nonarchimedean local field and \(K = F^{\mathrm{ur}}\). \(H\)
is a connected reductive \(K\)-group, and \(\Theta\) is a finite group
of order prime to the residue characteristic acting on \(H\) by
\(\theta\). \(c : C \to H\) represents \(H^\Theta\)
(`IsFixedPointRepresentation`). \(j : G \to C\) is an open immersion
from a connected reductive group \(G\), with
\(\varphi = j \gg c : G \to H\). Every split central torus of \(G\) is
central in \(H\) (`IsCentralSplitToriCentral`, the reduction of
KP 12.3.2). `BH` and `BG` are building data of \(H\) and \(G\) over
\(K\), and \(\rho\) is an action of \(\Theta\) on the reduced building
\(B(H)\) by chart isomorphisms along \(\theta\)
(`IsThetaBuildingAction`).

Write \(S \to G\) for the maximal split torus `BG.i` and \(S_H\) for
`BH.S`. Write \(S(K)^1\) for the bounded part of \(S(K)\), the points
on which every character has valuation zero
(`characterValuationKernel`). It is the group \(S(K)_b = S(O)\) of KP.

## Statement

There are \(h \in H(K)\), a homomorphism \(f : S \to S_H\) and an affine
map \(a : A(S) \to A(S_H)\) of apartments with the following
properties.

1. \(h f(s) h^{-1} = \varphi(s)\) for \(s \in S\), as morphisms of group
   schemes. So \(h S_H h^{-1}\) is a maximal split torus of \(H\)
   containing \(\varphi(S)\).
2. The linear part of \(a\) is the map on real cocharacters induced by
   \(f\), on the quotients by the annihilators of the relative roots.
3. \(a\) is injective.
4. \(h \cdot a(n \cdot x) = \varphi(n) \cdot (h \cdot a(x))\) for every
   \(K\)-point \(n\) of the normalizer of \(S\) in \(G\) and every
   \(x \in A(S)\).
5. Every point \(h \cdot a(x)\) is fixed by every \(\rho(t)\).
6. Every point of \(B(H)\) fixed by every \(\rho(t)\) and by every
   \(\varphi(s)\), \(s \in S(K)^1\), equals \(h \cdot a(x)\) for some
   \(x \in A(S)\).

Properties 5 and 6 say that the image of the chart
\(x \mapsto h \cdot a(x)\) is exactly the set of points fixed by
\(\Theta\) and by \(\varphi(S(K)^1)\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), with the
authors' *Corrections and additions* (1 November 2024), Chapter 12,
PDF pp. 47–48.

- Proposition 12.1.4 and Corollary 12.1.5(2), printed pp. 438–439
  (PDF pp. 469–470). The points fixed by \(S(O)\) form the enlarged
  building \(\tilde B(Z_H(S))\) of the centralizer. KP view it inside
  the building of \(H\) as the union of the apartments of the maximal
  split tori containing \(S\) (§12.1, printed p. 437). In the reduced
  building of \(H\), the points fixed by \(S(O)\) are therefore those
  lying in such an apartment.
- Proposition 12.4.1 in its corrected form (printed p. 446, PDF p. 477,
  replaced on corrections PDF p. 47). Let \(H'\) be the derived subgroup
  of \(H\) and \(S'\) the maximal subtorus of \(S\) in
  \((H'^\Theta)^0\). For a \(\Theta\)-fixed point \(x\) of
  \(\tilde B(Z_{H'}(S))\) and every apartment \(A\) of that building
  containing \(x\), \(A^\Theta = V(S') + x = \tilde B(Z_{H'}(S))^\Theta\).
  Since the building of \(H'\) is the reduced building of \(H\), this
  identifies the fixed locus in the enlarged building of \(Z_{H'}(S)\)
  with the fixed locus \(A^\Theta\) of a suitable apartment \(A\) of the
  reduced building of \(H\).
- Proposition 12.4.6 with its proof (printed pp. 447–448,
  PDF pp. 478–479) and Proposition 4.4.3. The normalizer
  \(N_G(S)(K)\) acts on \(\tilde B(Z_{H'}(S))^\Theta\) by affine
  transformations whose derivatives are its Weyl group action on
  \(V(S')\). The centralizer \(Z_G(S)(K)\) acts by translations through
  \(\nu\). This gives the unique \(N_G(S)(K)\)-equivariant affine
  isomorphism from \(A(S)\) onto \(\tilde B(Z_{H'}(S))^\Theta\) covering
  the identity of \(V(S')\). The proof of Theorem 12.7.1 uses it
  (printed p. 458, PDF p. 489).

The statement is a derived formulation in the reduced building. Under
the reduction of KP 12.3.2, the image of \(V(S)\) in the translation
space of the reduced apartment of \(h S_H h^{-1}\) is that of
\(V(S')\). The map \(a\) followed by translation by \(h\) is KP's
identification of \(A(S)\) with \(A^\Theta\), where \(A\) is the
apartment of \(h S_H h^{-1}\).
