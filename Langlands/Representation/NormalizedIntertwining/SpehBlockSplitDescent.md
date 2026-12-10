# Holomorphy by descent from a refined normalized operator

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3,
printed p. 623, deduce the holomorphy of a normalized intertwining operator `N(σ, π, ·)`
from that of an operator `N(τ, ρ, ·)` attached to a refinement `ρ` of `π`: the induced
representations of `π` embed into those of `ρ`, the unnormalized operators agree on the
embedded subspace, and the normalizing factors agree. This module proves the holomorphy
part of that descent, and the composition of normalized operators along a pair of
permutations satisfying the normalized cocycle relation.

## Chamber comparison at regular points

`normalizedHolomorphicAt_of_chamberComparison_of_isRegularAt` is the holomorphy part of
`normalizedHolomorphicAt_of_chamberComparison`, without that theorem's nonvanishing
hypothesis. Its data are inversion pair factors `(L, e)` of `(σ, π)`, a self-dual
unnormalized presentation `P₀` of `M(σ, π, ·)`, a rational family `Q` from `I(π, ·)` to
`I(ρ, η(·))`, and injective maps `E t` from `I(σπ, σt)` to `I(ρ, η t)` given by a fixed map
`Echart` on compact charts. On a nonempty open set `U` where `P₀` is regular and the
normalizing numerator `a` does not vanish, the comparison `a(t) Q(t) = b(t) E t ∘ P₀(t)`
(with `b` the normalizing denominator) is assumed at the regular points of `Q`. If `Q`
is regular at `s`, then `N(σ, π, ·)` is holomorphic at `s`.

Proof. The set `V` of points of `U` where `Q` is regular is open, and it is nonempty:
otherwise the analytic denominator of `Q` would vanish on `U`, hence everywhere, against
regularity at `s`. Clearing denominators turns the comparison into an identity of
numerators on `V`. It shows that the numerator of `Q` takes values in the image of `E`,
so `RationalFamily.exists_imageDescent` gives a rational family `R` with the denominator
of `Q` and `E ∘ R = Q`. Injectivity of `E t` and `RationalFamily.smul_num_eq_of_isOpen`
(identity on a nonempty open set of analytic families) show that `R` satisfies the defining
relation `a · R = b · P₀` of a normalized presentation of `N(σ, π, ·)`, and `R` is regular
at `s` because its denominator is that of `Q`.

## Pullback comparison

`normalizedHolomorphicAt_of_pullbackComparison` takes an affine map
`u(t)_j = t_{f j} + v_j` from the parameters of `π` to those of `ρ`, maps
`E t : I(π, t) → I(ρ, u t)`, and injective maps `D t : I(σπ, σt) → I(τρ, τ u(t))`, both given
by fixed maps on compact charts. On a nonempty open set the unnormalized integrals are
assumed to satisfy `D t ∘ M(σ, π, t) = M(τ, ρ, u t) ∘ E t`, and the normalizing factors of
`(σ, π, t)` and `(τ, ρ, u t)` to have the same numerator and denominator. If `N(τ, ρ, ·)`
has a normalized presentation `R` regular at `u s`, then `N(σ, π, ·)` is holomorphic at `s`.

Proof. `Q = RationalFamily.affinePullback f R v` has denominator `t ↦ R.denAt (u t)` and
value `R.value (u t) ∘ E t`. The comparison hypothesis, the normalized relation of `R` and
the agreement of the normalizing factors give the chamber comparison for `Q` with the maps
`D t`, and the first theorem applies at `s`.

## Composition along the cocycle relation

`exists_normalized_compose_of_cocycleAt`: let normalized presentations `P₁` of
`N(σ, π, ·)` and `Q` of `N(σ', σπ, ·)` be regular at `s` and at `σs`. If the cleared cocycle
relation `CocycleAt σ σ' π` holds (for instance when the lengths add,
`cocycleAt_of_length_additive`), the composite family `P₁.compose Q` is a normalized
presentation of `N(σ'σ, π, ·)`, regular at `s`, whose value at `s` is the composite of the
two values. The proof takes inversion pair factors (`inversionPairFactorsExistence`) and an
unnormalized presentation (`unnormalizedPresentationExistence_proof`) of `σ'σ`, forms the
normalized scale `normalizedScale L e P₀`, and compares it with the composite through the
cocycle relation, using `RationalFamily.compose_denAt` and `RationalFamily.compose_num`.

`cocycleAt_compose` restates the cleared cocycle relation for the composite presentation.
`IsNormalizedValue.eq_comp_of_cocycleAt` concludes: under the cocycle relation, any
normalized value `A` of `σ'σ` at `s` is `Q.value (σs) ∘ P₁.value s`, since a normalized
value is the value of some normalized presentation regular at `s`, and two such
presentations have the same value there.
