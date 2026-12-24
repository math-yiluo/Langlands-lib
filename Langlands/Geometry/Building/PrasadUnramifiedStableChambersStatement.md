# Two stable chambers in a single special apartment chart

`Langlands.Geometry.Building.PrasadUnramifiedStableChambersStatement` is a
geometric input to `PrasadUnramifiedTransporterStatement`. Let $F$ be a
nonarchimedean local field, $K$ its maximal unramified field
`inertiaFixedField F`, and $G$ a connected reductive group over $F$. The
statement takes connected reductivity of $G_K$ explicitly for the building
data. For each of two closed inclusions $T,T'\to G$ of commutative group
schemes it requires a factorization of a maximal $F$-split torus through
the inclusion and maximal splitness of its scalar extension over $K$.
The two maximal $F$-split tori may differ.

On $T_K$ take an actual KP apartment datum $D$ for the order of the
maximal unramified valuation and a centralizer datum $C$ satisfying
`IntegerValuation.IsOmegaCompatible`. Assume coefficient stability of
$D$. Let $t\in G(K)$ and $e:T_K\simeq T'_K$ satisfy the conjugation
square, so conjugating the first inclusion by $t$ gives the second
inclusion composed with $e$.

There are regular points $x,y$ of $D$ such that for every coefficient
automorphism $\sigma\in\operatorname{Aut}(K/F)$ there are

* a source normalizer point $d$ with value $t^{-1}\sigma(t)$, and
* an affine automorphism $a$ preserving the source affine roots and
  agreeing pointwise with the action of $\sigma$ in
  `UnramifiedBuildingDescent.semilinearData`,

for which $x$ and $a(x)$ are in the same sign facet, and $y$ and
$d\cdot a(y)$ are in the same sign facet. Regularity means that no
affine root vanishes there. The two points thus describe ordinary
chambers. Neither point is required to be fixed individually.

## Origin and scope

This is a derived change of coordinates for the stable chamber input to
special apartment transport. `unramifiedSpecialApartmentChamber` supplies
a stable chamber on each special apartment. The target data can be
constructed by `KPApartmentData.transport` and `CentralizerDatum.basedTransport`.
`KPApartmentData.galoisStable_transport_inner` and
`KPApartmentData.galoisAction_apartmentTransport_inner` from
`ConjugateApartmentGaloisComparison` relate the two coefficient actions.
`KPApartmentData.conjugateApartmentIdentification_transport` expresses the
difference of conjugators by the source normalizer action, and
`CrossTorusAffineRoots` transports root membership and evaluations. This
explains why no additional identification or apartment datum on $T'_K$
appears in the hypotheses. The proposition concerns only the stable
chambers, without any assumption on the intersection of the apartments
or any assertion of descent of $t$.
