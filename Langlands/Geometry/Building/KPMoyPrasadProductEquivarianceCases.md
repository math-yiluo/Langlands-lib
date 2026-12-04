# Two cases of the equivariance of the specified product Moy–Prasad homomorphism

The module `KPMoyPrasadProductEquivariance` states the equivariance of the
specified product Moy–Prasad homomorphism in alternative (1) of
Kaletha–Prasad §13.5 as the conjunction
`MoyPrasadProductEquivarianceStatement` of an automorphism clause over
\(K=F^{\mathrm{ur}}\), a coefficient clause and an automorphism clause over
\(F\). This file states two cases of the automorphism clauses. Each statement
repeats the binders and the conclusion of the clause it restricts and adds one
hypothesis.

- `UnramifiedMoyPrasadProductMatchedTorusStatement` is
  `UnramifiedMoyPrasadProductEquivarianceStatement` with the added hypothesis
  that \(\theta\) carries the maximal split torus of `B` to that of `B'`:
  there is an isomorphism `e : B.S ≅ B'.S` with
  `B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i`. This is the
  torus condition `he` of `MaximalUnramified.BuildingData.AutomorphismMapsPoint`
  for the automorphism \(\theta\) itself. The point relation
  `B.AutomorphismMapsPoint B' θ x x'` keeps its inner element \(g\); its
  witness applies \(\theta\) first and then conjugation by \(g\). Since
  \(\theta\) and \(\operatorname{Int}(g)\circ\theta\) both carry the split
  torus of `B` to that of `B'`, conjugation by \(g\) carries the split torus
  of `B'` to itself.
- `UnramifiedMoyPrasadProductCongruenceRangeStatement` is
  `UnramifiedMoyPrasadProductEquivarianceStatement` with the added hypothesis
  `MoyPrasadCongruenceRange r s`: \(r=r_0+n\) with \(0\le r_0<1\), a
  positive integer \(n\), and \(s\le r_0+2n\). This is the depth condition
  of alternative (2) of §13.5.
- `BaseMoyPrasadProductCongruenceRangeStatement` is
  `BaseMoyPrasadProductEquivarianceStatement` with the same added hypothesis
  `MoyPrasadCongruenceRange r s`. Like the clause it restricts, it takes
  `MoyPrasadUnramifiedLiftTransportStatement` as a premise.

`MoyPrasadProductEquivarianceCasesStatement` is the conjunction of the three.
The theorems `UnramifiedMoyPrasadProductEquivarianceStatement.matchedTorus`,
`UnramifiedMoyPrasadProductEquivarianceStatement.congruenceRange` and
`BaseMoyPrasadProductEquivarianceStatement.congruenceRange` derive each
statement from the clause it restricts by instantiating that clause and
discarding the added hypothesis, and
`MoyPrasadProductEquivarianceStatement.cases` combines them.

The general automorphism clause is not among these cases because the printed
proof does not supply one of its steps. The proof of Theorem 13.5.1 derives
the independence of the maximally split maximal torus from the functoriality
of the torus and root comparisons and from Proposition 7.7.5: two maximally
split maximal tori whose apartments contain \(x\) are conjugate under the
depth-zero group \(G(K)_{x,0}\). Functoriality gives
\(\varphi^{kTk^{-1}}=\operatorname{Ad}(k)\circ\varphi^{T}\circ
\operatorname{Int}(k)^{-1}\) for \(k\in G(K)_{x,0}\), so the clause for
arbitrary automorphisms is equivalent to the \(G(K)_{x,0}\)-equivariance of
the product map \(\varphi^T\) of a single torus. Equivariance under
\(T(K)_0\) and under elements that permute the root pieces follows from
functoriality; this is the situation of the matched-torus case. Equivariance
under a root subgroup \(U_{a,x,0}\) requires
\(\varphi([g^{-1},u])\equiv(\operatorname{Ad}(u)-1)\,\varphi(g)\) modulo
the depth-\(s\) lattice, a comparison of group commutators with Lie brackets
that the book does not give. In the range of alternative (2) the product map
agrees with the congruence comparison `MaximalUnramified.BuildingData.IsMoyPrasadCongruenceHom`,
whose equivariance is the statement `MoyPrasadCongruenceEquivarianceStatement`.
The constant-depth construction in alternative (2) applies for \(r\geq 1\)
and \(s\leq r+\lfloor r\rfloor\).

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
the alternatives (1) and (2) of §13.5 and Theorem 13.5.1(2) with its proof
under alternative (1), printed pp. 474–476 (PDF pp. 505–507), and
Proposition 7.7.5. The retained book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`). The
corrections of 1 November 2024 have no entry for Theorem 13.5.1.
