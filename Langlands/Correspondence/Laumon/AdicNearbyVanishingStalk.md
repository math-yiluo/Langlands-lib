# Finite generation and continuous finite models of the adic nearby and vanishing stalks

`adicNearbyVanishingStalk` proves `AdicNearbyVanishingStalkStatement` in universe `u`.
Let `k` be a finite field and `f : X ⟶ Spec (endRing k)` a quasi-compact chart locally of
finite type. For every prime `ℓ` different from the characteristic of `k` and every rational
point, two things hold. The integral stalk cohomology of the nearby cycles `Ψ(B)` and of the
vanishing cycles `Φ(B)` is a finitely generated `Γ 𝒪_L`-module for every finite extension `L`
of `ℚ_ℓ` in `ℚ̄_ℓ` and every derived complete bounded constructible `𝒪_L`-complex `B`. The
rational stalk cohomology of `Ψ(K)` with `rationalNearbyStalkAction` satisfies
`IsContinuousFiniteModelStalk` for every bounded constructible `ℚ̄_ℓ`-complex `K`. Moreover there
is one system `S` on the vanishing cycles with `S.IsSystem` and
`IsFiniteVanishingStalkContinuous S` such that, for every such `ℓ`, rational point and `K`, the
rational stalk cohomology of `Φ(K)` with `rationalPointStalkAction` through `S.act` satisfies
`IsContinuousFiniteModelStalk`.

The proof composes three theorems of the Library:

1. `vanishingCyclesMaps` proves `VanishingCyclesMapsStatement`. This gives maps on the chosen
   vanishing cycles of every strict chart that are functorial, equivariant for the arithmetic
   action and compatible with coefficient changes.
2. `finiteNearbyVanishingStalkActionFromMaps` proves
   `FiniteNearbyVanishingStalkActionFromMapsStatement`, the implication from
   `VanishingCyclesMapsStatement` to `FiniteNearbyVanishingStalkActionStatement`. Applied to
   `vanishingCyclesMaps`, it gives the finite-level theorem: finiteness of the nearby and
   vanishing stalks with finite coefficients, and continuity of their Galois actions.
3. `adicNearbyVanishingStalkReduction` proves `AdicNearbyVanishingStalkReductionStatement`, the
   implication from `FiniteNearbyVanishingStalkActionStatement` to
   `AdicNearbyVanishingStalkStatement`. Applied to the finite-level theorem, it gives the
   statement. The system `S` of the second clause is the one that the finite-level theorem
   provides.

The finite level is the setting of the classical sources: the action of SGA 7 XIII, 1.3.2
(1.3.2.2), p. 94, on the stalks of the derived functors of 2.1.1, pp. 98–99, and the
finiteness of SGA 4½, *Th. finitude*, Théorème 3.2, p. 244, and Proposition 3.7, p. 247. Those
sources state the finiteness for torsion coefficients. The integral and rational levels are
derived from the finite level in the pro-étale formalism, as described in the section "The
integral and rational levels" of `NearbyCycleContinuity.md`. Laumon 1987, (2.4.2.2)–(2.4.2.3),
p. 163, uses the rational vanishing stalks as representations of the Galois group.
