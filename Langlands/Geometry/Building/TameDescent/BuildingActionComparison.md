# Automorphisms and the Weil comparison of buildings

`ValuationBuildingData.equivariantBuildingIso_symm` inverts a building
isomorphism equivariant along an equivalence of rational-point groups.
Facets and apartments transfer through the equivalence on subsets. To obtain
an inverse chart over any translated target apartment, start from the chart
comparison for the source base apartment. Translate its inverse using the
inverse rational-point equivalence. Equivariance of the inverse follows by
applying the original building isomorphism to both sides of the action identity.

`KPBuildingAssignment.exists_equivariantBuildingAction_of_aut` lifts an action
`θ : Θ →* Aut H` on a connected reductive group over a local field to an
action on its reduced building. `ValuationBuildingData.isoComparison` supplies
the building isomorphism for each `θ t`, equivariant along the rational-point
map of that group automorphism. This comparison uses conjugacy of maximal
split tori and the uniqueness of the valuation class in KP Proposition 6.2.6.

For two building isomorphisms with the same rational-point equivariance,
composing one with the inverse of the other gives an automorphism equivariant
for the identity of the rational-point group. `equivariantBuildingAutomorphism`
makes this composite the identity by building rigidity, the isomorphism form
of KP Corollary 4.2.21. Apply uniqueness to the identity and to products.
The rational-point map preserves composition, so the chosen isomorphisms
form a group homomorphism. This gives the action on the Weil-restricted
building used in the proof of KP Theorem 12.9.2.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  Proposition 6.2.6, Corollary 4.2.21 and Theorem 12.9.2 (printed p. 464).
  Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Kaletha and Prasad, *Corrections and additions*, version of 1 November 2024,
  replacement proof of Corollary 4.2.21 on PDF p. 29.
  Literature ID `kaletha-prasad-2024-corrections`.
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
