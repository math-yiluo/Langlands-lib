# The specified Moy–Prasad homomorphism in the weakly induced range

Let \(K=F^{\mathrm{ur}}\). At positive depths \(r\le s\le 2r\), use
a maximal split torus with weakly induced torus centralizer \(T\).
`MaximalUnramified.BuildingData.IsMoyPrasadProductHom` specifies a
homomorphism from \(G(K)_{x,r}\) to the quotient of the depth-\(r\)
and depth-\(s\) Lie lattices.

- On the image of \(T(K)_r\) it gives the Proposition B.6.9 map
  `minimalCongruentMoyPrasadOfWeaklyInduced`, evaluated on the class of
  the torus point and followed by the differential of \(T\hookrightarrow G_K\).
  `moyPrasadWeaklyInducedTorusHom` composes the quotient isomorphism with
  the quotient projection.
- On the block \(U_{a,x,r}U_{2a,x,r}\) of each indivisible root \(a\),
  it gives the comparison specified by `IsMoyPrasadRootHom`, followed by
  the inclusion of Lie block quotients. The root comparison uses
  Proposition A.5.19 on admissible congruence models and the Appendix C
  coordinate prescription for multipliable roots.

Both restrictions are expressed by squares on representatives
(`MoyPrasadHom.Commutes`). The depth groups and lattices are the
constructed ones in `UnramifiedMoyPrasadHom`. Since the depth-\(r\)
torus image and indivisible root blocks generate the depth-\(r\) group,
the restrictions determine the homomorphism once each root comparison
is fixed.

`ParahoricBuildingData.IsMoyPrasadProductHomInLift` specifies a map over
\(F\) by the square with \(g\mapsto g_K\) and `GenericLie.baseChangeMap`
in the given special-torus apartment lift. It includes the depth
inclusions of `IsUnramifiedMoyPrasadCompatible`.
`IsBaseMoyPrasadProductHom` uses the chosen lift
`ParahoricBuildingData.unramifiedApartmentLift`.

Source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Propositions A.5.19 and B.6.9, Appendix C §C.4 and Proposition C.5.1,
and the proof of Theorem 13.5.1 under alternative (1) (printed
pp. 475–476, PDF pp. 506–507). The retained book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
