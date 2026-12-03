# Equivariance of the specified product Moy–Prasad homomorphism

`MoyPrasadProductEquivarianceStatement` gives equivariance in alternative
(1) of Kaletha–Prasad §13.5. It assumes a weakly induced maximally
split maximal torus over \(K=F^{\mathrm{ur}}\) and \(0<r\le s\le 2r\).
The scope of Theorem 13.5.1(2) is alternatives (1) and (2).
Equivariance is not asserted under alternative (3) alone.

Over \(K\), `UnramifiedMoyPrasadProductEquivarianceStatement` uses
`MaximalUnramified.BuildingData.AutomorphismMapsPoint` to express the
image of the point in the reduced building. It asserts that the
automorphism on points and its differential identify the depth groups
and Lie lattices at both \(r\) and \(s\). The representative square
`MoyPrasadHom.Commutes` says that the image of the product comparison
under transport is the product comparison at the transported point.
Taking the identity automorphism compares product maps in two
apartments representing the same point.

`UnramifiedMoyPrasadProductGaloisStatement` expresses the compatibility
with coefficients at a lifted point. If the product homomorphism
sends \(g\) to the class of \(X\), applying
\(\sigma\in\operatorname{Aut}(K/F)\) gives depth-\(r\) representatives
\(\sigma g,\sigma X\), and the same map sends \(\sigma g\) to the class
of \(\sigma X\). The actions are `rationalConjugate` and
`genericLieGaloisConjugate`.

Over \(F\), `BaseMoyPrasadProductEquivarianceStatement` takes
`MoyPrasadUnramifiedLiftTransportStatement` as an explicit premise.
It uses the groups `P.minimalCongruentMoyPrasad` and the actual
lattices `P.moyPrasadLie` with `MoyPrasadModelStatement` supplying their
models. The conclusion `P.MoyPrasadEquivariantAt` gives the depth
identifications and quotient square for every rational automorphism
\(\theta\) with \(\theta[x]=[x']\) in the chart sense of
`P.AutomorphismMapsPoint`. In particular, if \(g\in G(F)\) satisfies
\(g\cdot[x]=[x']\), set \(\theta=\operatorname{Int}(g)\). The point
map is conjugation by `rationalPoints_map_innerIso`, and `IsChartIso.smul`
supplies the witnesses \(\Phi=g\cdot{}\), \(c=g\) and the identity affine
map. The conclusion then gives conjugation on the group quotients and
the adjoint action on the Lie quotients.

Source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1(2) and the proof under alternative (1), printed
pp. 475–476 (PDF pp. 506–507). The torus comparison is functorial by
Proposition B.6.9. The root comparisons use the naturality of the
congruence comparison and the unitary coordinate formula in Appendix C.
Proposition 7.7.5 gives conjugacy of the tori at the point, and the proof
of Theorem 13.5.1 uses coefficient equivariance for descent.
The retained book is `kaletha-prasad-2023-bruhat-tits-new-approach`
(SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The 1 November 2024 corrections add Remark B.10.15 on coefficient
stability of the minimal congruent torus filtration. They have no
entry for Theorem 13.5.1.
