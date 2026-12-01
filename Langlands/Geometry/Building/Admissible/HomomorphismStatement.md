# Admissible maps for homomorphisms satisfying the lift condition

This module states `Langlands.Geometry.Building.AdmissibleHomomorphismStatement` for the
buildings of a valid KP building assignment satisfying unramified descent. It states the result
and does not prove it.

## Statement

Let `𝔅` be a KP building assignment with `𝔅.IsValid` whose datum for every connected reductive
group over every nonarchimedean local field satisfies unramified descent
(`KPBuildingDatum.SatisfiesUnramifiedDescent`). For every nonarchimedean local field `F` and every
homomorphism `f : G ⟶ H` of connected reductive groups over `F` satisfying the lift condition of
KP p.492 (`SatisfiesLiftCondition f`, from `Langlands.Geometry.Building.Admissible.LiftCondition`),
there is an `f`-admissible map `B̃(G) → B̃(H)` between the assignment's enlarged buildings.

## Relation to the source

KP Chapter 14 (printed p.490): "What we will show is that an `f`-admissible map always exists",
for homomorphisms satisfying the condition imposed on p.492. The argument of the source: `f`
factors as a quotient map `G → f(G)` followed by a closed immersion `f(G) → H` (p.492); the
quotient map has an admissible map of enlarged buildings (Proposition 14.1.1, which uses the lift
condition); the closed immersion has an admissible embedding (Corollary 14.7.3 with §14.8); and
composites of admissible maps are admissible (Fact 14.0.2). The lift condition of `f` is the
condition on the quotient map `G → f(G)`. In characteristic zero it always holds (p.492).

No canonical map and no uniqueness is asserted: admissible maps depend on choices.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: Chapter 14 introduction, Fact 14.0.2 (printed p.490), the image `f(G)`, the factorization
and the lift condition (printed p.492 / PDF p.523), Proposition 14.1.1 (printed p.493),
Corollary 14.7.3 and §14.8 (printed pp.505–508).
The authors' corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
