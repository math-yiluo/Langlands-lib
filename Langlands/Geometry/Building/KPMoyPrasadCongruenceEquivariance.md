# Equivariance of the congruence Moy–Prasad homomorphism

`MoyPrasadCongruenceEquivarianceStatement` is the integer-shift
case of KP Theorem 13.5.1 (2), with clauses over the maximal
unramified field and over the base field. The range is alternative
(2) of KP §13.5. KP Theorem 13.5.1 (2) asserts equivariance only
under alternative (1) or alternative (2). Alternative (3) alone lies
outside the scope of the equivariance assertion, and no statement
here concerns it.

In the clause over \(K=F^{\mathrm{ur}}\), the point relation is
`MaximalUnramified.BuildingData.AutomorphismMapsPoint`. It compares
apartment points from any two unramified building data for the group,
along the specified automorphism. The two maps in the conclusion
satisfy `IsMoyPrasadCongruenceHom`, so the square concerns the projected
Proposition A.5.19 homomorphisms. The group and Lie lattice image
equalities hold at both \(r\) and \(s\). The representative square
says that applying the homomorphism to the transported point gives
the class of the differential of a representative of the original
value. The depth-\(s\) image equality makes this independent of
the Lie representative. The square is on the depth-\(r\) subgroups
and the Lie quotients. The kernel formula in the existence statement
then gives the square on the group quotients.

In the clause over \(F\), `MoyPrasadUnramifiedLiftTransportStatement`
is the explicit geometric input that relates the lifted points for a
rational automorphism. `MoyPrasadModelStatement` is the explicit
input for the models that define `P.moyPrasadLie`. The maps satisfy
`IsBaseMoyPrasadCongruenceHom`, which identifies each of them by
compatibility with the congruence comparison in the chosen lift.
`MoyPrasadEquivariantAt` uses the image equalities
\(\theta(P_{x,t})=P_{x',t}\) and
\(d\theta(\mathfrak g_{x,t})=\mathfrak g_{x',t}\) for \(t=r,s\), with
`GenericLie.map` over the integers of \(F\) as the differential,
and expresses the square on representatives as over \(K\).

For \(g\in G(F)\), the rational-point homomorphism of
\(\operatorname{Int}(g)\) is conjugation by `rationalPoints_map_innerIso`.
With \(c=g\) and \(e=\mathrm{id}\), `KPApartmentData.IsChartIso.smul`
gives the chart isomorphism \(\Phi=g\cdot{}\). If \(g\cdot[x]=[x']\),
this gives `ParahoricBuildingData.AutomorphismMapsPoint` and hence
the inner automorphism case.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 13.5.1 (2) and its proof, and Proposition A.5.19.
The corrections of 1 November 2024 have no entry for Theorem 13.5.1.
