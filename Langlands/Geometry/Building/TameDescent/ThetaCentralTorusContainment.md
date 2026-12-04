# Torus containment through the equivariant central lift

## Setting

`F` is a nonarchimedean local field, `K = F^ur` is the actual field
`inertiaFixedField F`, and `R = fixedFieldIntegers F` is its integer ring, a
Henselian discrete valuation ring with algebraically closed residue field
`κ`. `H` is an affine group scheme over `K`,
`B : MaximalUnramified.BuildingData F H` is building data for `H` over `K`,
and `Θ` is a group acting on `H` by `θ`. For a commutative `K`-group `S` write
`S(K)^1 = characterValuationKernel (valuation F) S.toGrp` for the rational
points on which every character has valuation zero; when `S` is a split
torus, as in the results below, this is its bounded subgroup.

## Results

`CentralTorusModelData.exists_factor_of_zero_pairing` concerns a split
torus `U` over the integers `R` with a map `f` into a closed split integral
torus `T` of the neutral model, where `T` contains the central lift `L`.
Suppose every specialized cocharacter of `U` pairs to zero with every root
of the special fibre of `T` in the reductive quotient. Then `f` factors
through `L`. The residue map of `f` is central (`rootAnnihilatorCentrality`)
and therefore factors through the residue fibre of `L`. This factorization
lifts to `R` because homomorphisms of split tori extend from the residue
field. The two maps into `T` agree on residue fibres, since `T_κ` embeds in
the quotient, so they agree by cocharacter rigidity.

`exists_conjugate_fixedTorus_of_fixedTorusFacetData` assumes a finite group
`Θ` of order prime to the residue characteristic and a chart action `ρ`
along `θ`. It takes a homomorphism `i : S → H` from a split torus `S`, fixed
by every `θ t`, and fixed facet data `FixedTorusFacetData B ρ i y`. It produces `g ∈ H(K)` such that
`i ≫ Int(g)` is fixed by every `θ t`, and such that the image of every
bounded point of `S(K)^1` under `i ≫ Int(g)` fixes `y`. The proof follows.

Construct the neutral model of the fixed subset and lift the central split
torus of its reductive quotient. Extend the lift to an integral split torus
with maximal residue fibre. The torus of the common apartment also closes
as a split torus in the model. Integral conjugacy identifies it generically
with the containing torus. The conjugator is a point of the neutral model,
so changing the chart by this conjugator leaves the fixed subset and its
coordinates intact.

Extend the conjugated source homomorphism to a split integral source. Every
source cocharacter has a short positive step in the fixed subset. Quotient
roots therefore pair trivially with its specialization. The residue map to
the reductive quotient is central, and factors through the reduction of the
equivariant lift. The containing torus embeds in the reductive quotient in
the special fibre. Thus the factorization also holds in the containing
torus. Homomorphisms between split tori extend from the residue field and
are determined by their residue maps, which gives the integral factorization.

The original conjugated map and its transforms all lie in the same chart
torus because the central lift is equivariant. Short fixed steps and
ambient character values give equality of the maps. Bounded source points
map into the neutral model and fix the specified point.

The construction combines Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Lemma 9.4.33, p. 362 (directions on which the quotient roots vanish
give the central torus of the reductive quotient), Proposition 12.2.4,
pp. 441–443, and §12.3.1(2), pp. 443–444.
