# Automorphisms and unramified apartment lifts

`ParahoricBuildingData.AutomorphismMapsPoint` expresses
\(\theta([x])=[x']\) in the reduced building over \(F\). A chart
isomorphism \(\Phi\) along the rational-point homomorphism of \(\theta\)
takes \([x]\) to \([x']\). Its apartment chart has parameters \(c\)
and \(e\), so \(\Phi(h\cdot[y])=(\theta(h)c)\cdot[e(y)]\) and \(e\)
carries the affine roots onto the affine roots.

In the case \(\theta=\operatorname{Int}(g)\), take \(\Phi=g\cdot{}\),
\(c=g\) and \(e=\mathrm{id}\). The theorem `rationalPoints_map_innerIso`
identifies the rational-point map with conjugation by \(g\).
`KPApartmentData.IsChartIso.smul` gives the chart isomorphism with these
parameters. The point condition is then \(g\cdot[x]=[x']\).

Over \(K=F^{\mathrm{ur}}\), `MaximalUnramified.BuildingData.AutomorphismMapsPoint`
expresses point transport using `buildingComparison` between two apartment
data. Composing \(f\) with \(\operatorname{Int}(g)\) gives a square matching
the two split tori, which is the input of `buildingComparison`. The
comparison must take the source point to \(g\) times the target point.
Thus the translation by \(g\) cancels the extra inner automorphism.
For \(f=\mathrm{id}\) this is the relation encoded by
`MaximalUnramified.BuildingData.IsSameBuildingPoint`.

`MoyPrasadUnramifiedLiftTransportStatement` states the geometric
compatibility needed to apply this comparison upstairs. For every
pair of special tori and apartment lifts of \(P\), lifted points satisfy
the upstairs relation for the scalar extension of \(\theta\) when the
original points satisfy the downstairs relation. This is the formulation
of compatibility of automorphisms with the fixed building of unramified
descent in KP Theorem 9.2.7, using the apartment comparisons of KP §7.6.
KP Proposition 9.3.13 identifies the same fixed apartment for each
special torus containing the given maximal \(F\)-split torus. The proof
of KP Theorem 13.5.1 uses fixed-point compatibility when applying
functoriality over \(K\) and then descending to \(F\).

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §7.6,
Theorem 9.2.7, Proposition 9.3.13 and Theorem 13.5.1.
