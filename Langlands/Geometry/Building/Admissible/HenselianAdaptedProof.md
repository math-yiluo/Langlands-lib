# Adapted pairs over the maximal unramified extension

This module proves `Langlands.Geometry.Building.HenselianAdaptedStatement` in universe `u` as
the theorem `Langlands.Geometry.Building.henselianAdapted`. For `K = F^ur`, the proposition
uses specialness of `x` over `K` and of `θ_G x` over the given finite Galois splitting field
`ℓ`. It gives a unique closest reduced point `y` and adaptedness of `(x, y)` for every pair of
central coordinates over `K`.

## Proof

The proof follows KP's proof of Proposition 14.8.4: it combines Lemma 14.8.2 over `ℓ` with
Lemma 14.8.3. Because the Library form of Lemma 14.8.2 takes membership of the target point in
a torus locus as a hypothesis, the proof first derives that membership from Lemma 14.8.1, which
places `y₁` in an apartment of a maximal split torus of `H_ℓ` containing the image of the split
component of `G_ℓ`.

The base change `f_ℓ` of the closed immersion `f` is a closed immersion by
`IsClosedSubgroup.baseChange`. The forward implication of `maximalTorusBaseChange` makes the
base changes of `T` and `T'` maximal tori. The statement already makes these the chosen
maximal split tori of the two building data over `ℓ`. The proof obtains the split component
`aGℓ` of `G_ℓ` from `splitComponentStatement`. This is the split component of `G_ℓ` itself,
which can be larger than the base change of `A_G`.

Keep the central coordinates `c`, `c'` supplied by the stabilizer inclusion. The private lemma
`splitAdapted_of_stabilizer_le` carries out the argument over `ℓ` for arbitrary building data
of closed subgroups `G ⊆ H` over a finite extension `ℓ` of `K`, and the proof then applies it
to the building data over `ℓ` from the statement. The lemma writes the source reduced point as
`g • B.apartmentMap x₀`. Taking central coordinate `g⁻¹ • c` in this chart gives an enlarged
apartment representative of `(θ_G x, c)`. Lemma 14.8.1 (`stabilizerTorus`) supplies a target
chart through `(y₁, c')` with a compatible map `φ` of the chart tori.

The split component factors through the source chart torus via a morphism `j`, by
`IsSplitComponent.exists_commFactor_of_isMaximalSplitTorus`. Centrality makes conjugation by
`g` act trivially on the split component (`IsCentral.comp_innerIso_hom`). The chart square
therefore factors `aGℓ ≫ f_ℓ` through the target chart torus by `j ≫ φ`. This proves that
`(y₁, c')` lies in the enlarged torus locus of `aGℓ ≫ f_ℓ`. The first clause of Lemma 14.8.2
(`splitAdapted`) now gives adaptedness over `ℓ` from this membership, the given stabilizer
inclusion, and specialness of `θ_G x`.

Lemma 14.8.3 (`closestPointAdapted`) takes that adapted pair with central coordinates `c`,
`c'` and the specialness of `x` over `K`. It supplies both the unique minimizer of
`dist (θ_H y) y₁` over `y ∈ B(H)` and the adaptedness conclusion for all central coordinates
over `K`, which are the two conjuncts of the statement.

The application of `closestPointAdapted` and the two final comparisons are elaborated under
`with_reducible_and_instances` with the instance arguments given explicitly. This avoids
expensive unfolding of the base-changed group schemes during definitional unification.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition 14.8.4 and its proof are on p. 508 (PDF p. 539).
Lemmas 14.8.1–3 are on pp. 505–508 (PDF pp. 536–539).
The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave §14.8 unchanged.
