# Finite rank-one zeta coefficients of a summand

Godement and Jacquet, *Zeta Functions of Simple Algebras*, LNM 260
(1972), proof of Corollary 13.8, printed pp. 180–181, factor the global
zeta integral of a coefficient of an automorphic summand into local zeta
integrals of local coefficients. At a finite place `p` of the number
field `F`, with `B = F_p ⊗_F A`, this module supplies the local
coefficients used in that factorization.

## The coefficient

Let `ρ` be a complex representation of the local points `G(F_p)` of the
unit group scheme of `A`, let `ψ` be a linear functional and `w` a vector
of its space. `memberRankOneZetaCoefficient p ρ ψ w` is the function on
`B` that sends a unit `x` to `ψ(ρ(g) w)`, where `g` is the local point
corresponding to `x` under the unit chart `placeUnitChart p`, and sends a
nonunit to `0`. The lemmas `memberRankOneZetaCoefficient_unit` and
`memberRankOneZetaCoefficient_nonunit` record these two cases.

Suppose `ψ(w) = 1` and that the rank-one operator `v ↦ ψ(v) w` is smooth
of finite rank (`IsSmoothFiniteRank`): it is invariant under right
composition with `ρ(k)` for `k` in some compact open subgroup, and its
values are fixed by that subgroup. Then
`memberRankOneZetaCoefficient_local` proves two facts. The function lies
in `simpleCoefficients`, the smooth matrix coefficients of the model
transported to `Bˣ` by the continuous chart `memberZetaUnitChart`,
extended by zero. It also equals `1` on a neighborhood of the identity
in `Bˣ`. A compact open subgroup fixing both `w` and `ψ` makes the
coefficient bi-smooth, and the fixed-vector identity together with
`ψ(w) = 1` gives the value `1` on that subgroup.

## Occurrence in a summand

`DivisionMemberRankOneZetaCoefficientStatement` concerns a closed
irreducible subrepresentation `T` of
`L²([G]) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)` under
the canonical right action `canonicalL2RightAction`, an admissible
irreducible `ρ`, a pair with `ψ(w) = 1` whose rank-one operator is smooth
of finite rank, and a nonzero linear map `j : V → T` intertwining `ρ`
with the restriction of the right action to the local factor at `p`. It
states that the extended function belongs to `memberCoefficients hG p T`.
That set consists of the place coefficients `x ↦ ⟨y, R(x) z⟩` of two
vectors `y, z ∈ T`, both smooth at `p`, read through the same unit chart
and extended by zero.

`divisionMemberRankOneZetaCoefficient` proves the statement. Irreducibility
makes `j` injective. The rank-one realization theorem
`rankOneOccurrenceCoefficientRealization` then gives a compact open
subgroup `J` and a vector `y ∈ T` such that `y` and `j(w)` are fixed by
`J` and `ψ(ρ(g) w) = ⟨y, R(g) j(w)⟩` for every local point `g`. The two
vectors are therefore smooth at `p`, and the place coefficient of `y` and
`j(w)` agrees with the extended rank-one function on units and on
nonunits.
