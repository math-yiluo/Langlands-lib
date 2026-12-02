# Existence of the fixed-point embedding over \(K\)

`Langlands.Geometry.Building.FiniteGroupBuildingExistenceStatement` uses
the hypotheses of `FiniteGroupBuildingStatement`. Here \(K=F^{\mathrm{ur}}\)
for a nonarchimedean local field \(F\), and \(\Theta\) is a finite group of
order prime to the residue characteristic acting on a connected reductive
\(K\)-group \(H\). The morphism \(c:C\to H\) represents \(H^\Theta\), and
the connected reductive \(K\)-group \(G\) maps to \(C\) by an open immersion
\(j\). Every split central torus of \(G\) stays central along \(j\) followed
by \(c\), as in the reduction of Kaletha–Prasad §12.3.2.

For the given building data and any `IsThetaBuildingAction` \(\rho\) along
the action on \(H\), the proposition asserts the existence of an
`IsFixedPointEmbedding` along \(j\) followed by \(c\). Thus the map is an
equivariant injection onto the \(\rho\)-fixed set. On each apartment it
is given by an affine map into a translated ambient apartment, whose
linear part comes from the comparison homomorphism of split tori on the
cocharacter quotients. The exact apartment condition is
`MaximalUnramified.HasFixedPointApartmentComparison`, shared with
`FiniteGroupBuildingStatement`.

This is the existence clause of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 12.7.1(1), in the reduced setting of its proof
(printed pp. 458–459, PDF pp. 489–490). The proof there identifies the
fixed affine apartments and glues their translates using the building
presentation. The authors' corrections of 1 November 2024 replace
Proposition 12.4.1, correct the first sentence of Proposition 12.4.2,
and replace the first paragraph on printed p. 459 (corrections PDF
pp. 47–48).
