# Proof of KP Proposition 14.1.1

`Langlands.Geometry.Building.admissibleQuotient` proves
`Langlands.Geometry.Building.AdmissibleQuotientStatement.{u}`. The
construction takes the simply connected cover of the derived subgroup
of the source to a product \(N\times L\), with \(L\) the simply connected
cover on the target side. The lift is the second projection. The closed
image inclusion on the target side is an isomorphism by faithful
flatness of the original quotient. Thus the two maps from the covers
to the original groups form a commutative square with the second
projection and \(f\).

Use the building comparisons for simply connected derived covers and
central quotients to obtain equivariant building isomorphisms
\(A\colon B(N\times L)\simeq B(G)\) and \(E\colon B(L)\simeq B(H)\).
The product datum uses the product of the chosen split tori in the
factors. The affine projection of its valuation apartment descends
to the reduced building projection \(p\). Define the required map
\(\Phi=E\circ p\circ A^{-1}\). It is surjective and has surjective affine
charts. The commutative square gives equivariance along the rational
points of the source cover.

For full equivariance, conjugation by each \(g\in G(F)\) induces an
automorphism of the derived subgroup that lifts to its simply connected
cover. The map \(x\mapsto f(g)^{-1}\Phi(gx)\) therefore has the same
equivariance along the cover and still has surjective affine charts.
After transport by \(A\) and \(E\) it must equal \(p\) by rigidity of
the product projection. This proves full equivariance. The chart-torus
factorization for a surjective affine chart then gives admissibility.

For uniqueness, precompose a competing admissible map with \(A\).
Its base chart supplies a torus diagram that sends the second split
torus into the torus of the target chart, using the commutative square.
Consequently the inverse image of the entire target chart apartment
under \(E\) is preserved by \(L\)'s chosen split torus. This inverse image
is the base apartment of \(B(L)\). Inverting the matching affine chart
of \(E\) gives the competitor an affine chart into that base apartment.
The base-chart rigidity theorem makes the transported competitor equal
to \(p\).

The enlarged-building result uses `IsAdmissibleMap.prod_centralFactorMap`
and `IsAdmissibleEnlargedMap.exists_reduced_centralTranslate` from
`QuotientEnlarged`. The latter recovers a reduced admissible map from
each enlarged admissible map. Reduced uniqueness then identifies its
first coordinate with \(\Phi\).

The source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The lift condition is on printed p. 492 (PDF p. 523). Proposition 14.1.1
and its proof occupy printed pp. 493–494 (PDF pp. 524–525).
The formal proof implements the product argument of Lemmas 14.0.4
and 14.0.5, printed pp. 491–492, through projection of valuation
apartments and chart rigidity.
