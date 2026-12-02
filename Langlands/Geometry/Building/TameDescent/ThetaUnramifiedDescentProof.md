# Compatibility of building automorphisms with unramified descent

`Langlands.Geometry.Building.thetaUnramifiedDescent` proves
`ThetaUnramifiedDescentStatement.{u}`. Write \(K=k^{\mathrm{ur}}\), let \(C\)
be the supplied building datum over \(K\), and write \(\Gamma(\sigma)\) for
the supplied coefficient action. The theorem constructs a permutation
action on the reduced building of \(C\) by chart isomorphisms along
\(\theta(t)_K\). It commutes with \(\Gamma\), and the fixed-locus embedding
\(e\) intertwines it with the given action \(\rho\) over \(k\). The acting
group \(\Theta\) is arbitrary. [Statement](FiniteGroupBuilding.md)

## Uniqueness over the unramified field

`chartIso_eq_of_surjective` compares two chart isomorphisms \(\Phi,\Psi\)
of the same integer-valued building datum along a common surjective
rational-point homomorphism \(\phi\). A chart isomorphism intertwines the
group action on the entire quotient, since every point is a translate of
a standard apartment point. It also carries vertices to vertices by
transport of affine roots. For a standard apartment vertex \(x\), every
element of the one-stabilizer of \(\Psi(x)\) is \(\phi(g)\) for some
\(g\). Equivariance and the injectivity of \(\Psi\) imply that \(g\) fixes
\(x\), so \(\phi(g)\) fixes \(\Phi(x)\). The vertex fixed-locus theorem for
common apartments gives \(\Phi(x)=\Psi(x)\).
`MaximalUnramified.exists_order_eq_one` supplies the order-one element used
to obtain common apartments and the affine root system of \(C\).

On the standard apartment the agreement set is convex. The chart maps are
affine, and `KPApartmentData.smul_apartmentMap_lineMap_of_two_eq` identifies
their interpolations in the quotient whenever the endpoints agree. Every
closed facet is the convex hull of its vertices in translation-space
coordinates, with rank zero included. Thus the maps agree throughout the
standard apartment and, by equivariance, on all its translates. This is
the affine chart version of the vertex and convexity argument in the
corrected proof of KP Corollary 4.2.21.

## Constructing a lift

For an automorphism \(f\) of \(H\), choose a special torus \(T\) containing
the maximal split torus of the standard lower apartment. Conjugacy of
maximal split tori gives a rational translate \(g\) of the standard
apartment whose maximal split torus is the image under \(f\) of the original
one. The torus \(f(T)\) is special for this translated lower chart.
UR 2 gives translations \(h_1,h_2\in H(K)\) and injective affine maps
\(a_1,a_2\) into the standard upper apartment. In those coordinates \(e\)
maps the standard lower chart through \((h_1,a_1)\) and the chart at \(g\)
through \((h_2,a_2)\). The upper torus identifications are with \(T_K\) and
\(f(T)_K\), respectively.

Write \(\phi_K\) for the action of \(f_K\) on \(H(K)\) and set
\(c=\phi_K(h_1)^{-1}h_2\). The two torus comparisons and naturality of inner
conjugation give a torus square for \(\operatorname{Int}(c^{-1})\circ f_K\)
with the standard upper torus on both sides.
`IntegerValuationBuildingData.buildingComparison` and
`apartmentComparison` give the quotient and affine maps for that square.
This comparison uses the identification of the transported compatible
root-datum valuation class with the supplied class, in the form of KP
Proposition 6.2.6. Postcomposing the quotient comparison with translation
by \(c\) cancels the inner correction and gives the chart isomorphism
\(\Phi\) along \(\phi_K\). If \(a\) is its affine part, its formula on
translated charts takes \(h_1\cdot z\) to \(h_2\cdot a(z)\), using
\(\phi_K(h_1)c=h_2\).

## Restricting to the fixed building

Naturality on rational points (`rationalConjugate_map`) makes the
homomorphisms of \(H(K)\) induced by \(f_K\) and coefficient conjugation
commute. The two composites of \(\Phi\) and \(\Gamma(\sigma)\) are chart
isomorphisms along the same surjective homomorphism, so upper uniqueness
identifies them. By UR 1 and injectivity of \(e\), restricting \(\Phi\) to
the \(\Gamma\)-fixed locus and transporting it through \(e\) defines a
permutation \(\psi\) over \(k\) with \(e\psi=\Phi e\). Naturality of
`rationalExtend` makes \(\psi\) equivariant along \(f\).

The fixed-coordinate clauses of UR 2 yield
\(\operatorname{range}(a\circ a_1)=\operatorname{range}(a_2)\).
The affine equivalence \(d\) between the lower charts is obtained by
composing \(a\circ a_1\) with an affine left inverse of \(a_2\). The left
inverse is built from a linear left inverse and a chosen origin, and the
range equality makes \(d\) bijective. Its defining equation is
\(a_2\circ d=a\circ a_1\). UR 3 identifies the lower affine roots with the
nonconstant restrictions of upper affine roots along each \(a_i\).
Transport by an affine equivalence precomposes a root with the inverse
equivalence. The defining equation of \(d\) therefore identifies
transporting a restriction by \(d\) with restricting a transported root by
\(a_2\). The derivative is nonzero on either side precisely when it is
nonzero on the other. Since \(a\) carries the upper root set onto itself,
\(d\) carries the lower root set onto itself.

The chart equations for \(e\) and its injectivity give the formula for
\(\psi\) on the standard lower chart with translation \(g\) and affine
part \(d\). Equivariance extends the formula to all rational translates.
`ValuationBuildingData.isEquivariantBuildingIso_of_isChartIso` turns this
chart isomorphism into a building isomorphism equivariant along \(f\).

## The group action and compatibility

Choose \(\Phi_t,\psi_t\) by the construction for \(f=\theta(t)\).
The identity chart and the composite \(\Phi_s\circ\Phi_t\) have the
same respective rational-point homomorphisms as \(\Phi_1\) and
\(\Phi_{st}\). Upper uniqueness proves the identity and multiplication
laws for \(\rho_K(t)=\Phi_t\). Downstairs the composite
\(\rho(t^{-1})\circ\psi_t\) is a building isomorphism equivariant along
the identity of \(H(k)\). `equivariantBuildingAutomorphism` makes it the
identity, so \(\psi_t=\rho(t)\) and \(e\rho(t)=\rho_K(t)e\).

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*,
  Cambridge University Press, 2023
  (`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
  Axiom 4.1.17 (PDF p. 193) gives equivariant transport. Axiom 4.1.27
  (PDF p. 196) supplies the descent clauses UR 1–3. Corollary 4.2.21
  (PDF p. 206) gives the rigidity argument, Proposition 6.2.6
  (PDF p. 247) gives equipollence of compatible valuations, and §9.2.1
  (PDF pp. 356–357) describes the coefficient action. The proof of
  Theorem 12.9.2 (PDF p. 495) uses the two orders of taking fixed points
  under the commuting actions.
- Tasho Kaletha and Gopal Prasad, *Corrections and additions*, version of
  1 November 2024 (`kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`).
  PDF p. 29 replaces the proof of Corollary 4.2.21. PDF p. 39 revises
  the finite-orbit argument in §9.2.1 and adds the argument on fixed
  points of bounded coefficient-stable subgroups.
