# Proof of the existence of the fixed-point map over \(K\)

`Langlands.Geometry.Building.finiteGroupBuildingExistence` proves
`Langlands.Geometry.Building.FiniteGroupBuildingExistenceStatement.{u}`,
the existence part of Kaletha–Prasad Theorem 12.7.1(1) over
\(K = F^{\mathrm{ur}}\) in the reduced setting of KP §12.3.2. Here
\(\Theta\) is a finite group of order prime to the residue characteristic
acting on a connected reductive \(K\)-group \(H\) by \(\theta\),
\(c : C \to H\) represents the fixed points \(H^\Theta\), \(G\) is a
connected reductive group with an open immersion \(j : G \to C\), and
every split central torus of \(G\) is central in \(H\) along
\(j \gg c\). The building data of \(H\) and \(G\) are arbitrary, and
\(\rho\) is an action of \(\Theta\) on the reduced building of \(H\) with
`MaximalUnramified.IsThetaBuildingAction`: each \(\rho(t)\) is a chart
isomorphism along the automorphism \(\theta(t)\) of \(H(K)\), so
\(\rho(t)(g \cdot x) = \theta(t)(g)\, c_t \cdot e_t(x)\) for
\(g \in H(K)\) and apartment points \(x\), with some \(c_t \in H(K)\) and
an affine automorphism \(e_t\) of the apartment preserving the affine
roots (KP §12.2.1). The conclusion is an injective \(G(K)\)-equivariant
map from the reduced building of \(G\) onto the \(\rho\)-fixed points,
affine on apartments (`MaximalUnramified.IsFixedPointEmbedding`).

## Proof

The theorem applies three results of the Library, each instantiated at
the universe \(u\):

- `finiteGroupBuildingExistenceReduction`
  (`FiniteGroupBuildingExistenceReduction`) proves
  `FiniteGroupBuildingExistenceReductionStatement`, the implication
  `ThetaFixedApartmentStatement → ThetaFixedPointTorusStatement →
  FiniteGroupBuildingExistenceStatement`. Given the hypotheses of the
  target, it builds a fixed apartment chart
  (`MaximalUnramified.IsFixedApartmentChart`) for the maximal split torus
  \(S\) of the building data of \(G\) and glues its \(G(K)\)-translates
  with `IsFixedApartmentChart.exists_fixedPointEmbedding`.
- `thetaFixedApartment` (`ThetaFixedApartmentProof`) proves
  `ThetaFixedApartmentStatement`. It has the hypotheses of the target,
  including the centrality of split central tori along \(j \gg c\). For
  the maximal split torus \(S\) of the building data of \(G\), the points
  fixed by every \(\rho(t)\) and by the bounded points \(S(K)^1\) form the
  image of an injective, normalizer-equivariant affine chart of the
  reduced apartment of \(S\) (KP Proposition 12.1.4, corrected
  Proposition 12.4.1, Proposition 12.4.6).
- `thetaFixedPointTorus` (`ThetaFixedPointTorusProof`) proves
  `ThetaFixedPointTorusStatement`. It takes the building data of \(H\),
  the action \(\rho\) and an arbitrary prescribed maximal split torus
  \(i : S \to G\), and no centrality hypothesis. Every point fixed by
  every \(\rho(t)\) is then fixed by the image of \(g\, S(K)^1 g^{-1}\)
  for some \(g \in G(K)\) (KP Propositions 12.2.4 and 12.3.1). The
  reduction applies it to the maximal split torus of the building data
  of \(G\).

The proof term is
`finiteGroupBuildingExistenceReduction thetaFixedApartment thetaFixedPointTorus`.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 12.7.1(1) and its proof, printed pp. 458–459 (PDF pp. 489–490),
in the reduced setting of §12.3.2, printed pp. 444–445 (PDF pp. 475–476).
The compatibility of the action on the building with the action on
\(H(K)\) is that of §12.2.1, printed p. 439 (PDF p. 470). The pages of
the three results above give the source locations of their steps.
