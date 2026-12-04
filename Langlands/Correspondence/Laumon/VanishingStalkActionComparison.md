# Equivariance of the nearby-to-vanishing map on a rational stalk

This module supplies the arithmetic comparison of nearby and vanishing
stalks used in the proof of Laumon (1987), Proposition (2.5.3.1), printed
pp. 165–167. In the target-infinity cases the proof identifies vanishing
cycles with nearby cycles where the special restriction of the kernel
vanishes.

The first part works at an arbitrary point `y` of the strict special fibre
with values in a commutative ring `F`. For a map `g : C ⟶ C'` whose derived
pullback to `y` is invertible, `pointStalkCohomologyIsoOfIsIso` applies the
direct image to `Spec ℤ`, the coefficient sections and cohomology in degree
`n` to that pullback. This gives an isomorphism of stalk cohomology
modules, and `pointStalkCohomologyIsoOfIsIso_hom` records its forward map.
Suppose the semilinear maps `actC` and `actC'` for `σ` satisfy
`actC σ ≫ g = L(s_σ)^* g ≫ actC' σ`. Then
`pointStalkCohomologyIsoOfIsIso_equivariant` shows that the isomorphism
intertwines the two `pointStalkAction` maps for `σ` at `y`. The proof is
`pointStalkAction_naturality` followed by the cohomology functor.

`rationalPointStalkAction_eq_pointStalkAction` states that the action at
the lift of a `k`-rational point is the point-stalk action. It uses that
lift, the residue Galois map and its compatibility square.

The second part concerns the chosen specialization triangle
`Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` of the strict pullback `K` of a
complex `B`. `nearbyCyclesTriangleAction` is the canonical arithmetic
action `nearbyCyclesAction` on nearby cycles, typed on the second vertex of
this triangle. Let `act` be an action on `Φ(B)` satisfying
`IsVanishingCyclesAction`. For each `σ`, this gives a morphism from the
semilinear pullback of the triangle to the triangle itself, with second
component the nearby action and third component `act σ`.
`nearbyToVanishing_semilinear_of_isAction` extracts the commuting square
between these components and the second arrow of the triangle.
`isIso_pointMap_vanishingTriangle_mor₂` concerns a point `y` where the
pullback of `Li^* K` vanishes. Since derived pullback is triangulated, the
pullback of the triangle is distinguished, and its second arrow is invertible.
