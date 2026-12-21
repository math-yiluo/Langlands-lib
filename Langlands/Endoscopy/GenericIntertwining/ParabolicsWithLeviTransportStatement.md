# Conjugation and the sets `P(M)` of parabolic decompositions with Levi factor `M`

Module `Langlands.Endoscopy.GenericIntertwining.ParabolicsWithLeviTransportStatement`.
It imports `Langlands.Endoscopy.GenericIntertwining.LeviChambers` and states the
proposition `ParabolicsWithLeviTransportStatement`.

## Setting

`G` is a group with a topology in which it is a nonarchimedean topological group, and
`std : ι → Parabolic G` is a family of parabolic decompositions `std i = M_i ⋉ N_i`
(the standard ones of a model). For a subgroup `M`, the module `LeviChambers` defines
`parabolicsWithLevi std M`, Arthur's set `P(M)`: the decompositions `Q = M ⋉ N_Q`
(`Q : LeviParabolic M`) for which some `g ∈ G` satisfies `g M_i g⁻¹ = M`,
`g P_i g⁻¹ = Q.P` and `g N_i g⁻¹ = Q.N` for some `i`.

A Weyl lift `x : Lift D E` is an element `x̃ = x.rep` with `x̃ D.M x̃⁻¹ = E.M`.
`x.Transports Q Q₁` (for `Q` with Levi factor `D.M` and `Q₁` with Levi factor `E.M`)
says that `x̃ Q.P x̃⁻¹ = Q₁.P` and `x̃ Q.N x̃⁻¹ = Q₁.N`. `x.pullback` is the decomposition
`x̃⁻¹ E x̃ = (x̃⁻¹ E.P x̃, x̃⁻¹ E.N x̃)`, which has Levi factor `D.M`.

## Statement

`ParabolicsWithLeviTransportStatement` is the conjunction of three clauses, for every
such `G` and `std`:

1. For every `i`, `(std i).toLevi ∈ parabolicsWithLevi std (std i).M`: each standard
   decomposition lies in `P(M_i)`.
2. For every Weyl lift `x : Lift D E` and all `Q`, `Q₁` with `x.Transports Q Q₁`,
   `Q ∈ parabolicsWithLevi std D.M ↔ Q₁ ∈ parabolicsWithLevi std E.M`: conjugation by
   `x̃` maps `P(D.M)` onto `P(E.M)`.
3. For every Weyl lift `x : Lift D (std j)` into a standard decomposition,
   `x.pullback ∈ parabolicsWithLevi std D.M`.

## Use and origin

In Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups* (2013), §2.3, the normalized operators `R_{Q'|Q}(π_λ, ψ_λ)` are indexed by
`Q, Q' ∈ P(M)`, and (2.3.8) and Proposition 2.3.1 compare the operators for `M` and for
a Weyl conjugate `wMw⁻¹`; this uses that `Q ↦ w̃Qw̃⁻¹` maps `P(M)` onto `P(wMw⁻¹)`, which
is clause 2. When the index sets of two same-Levi families are `P(D.M)` and `P(E.M)`,
clause 2 is the compatibility of the index sets needed to compare the families by
conjugation with `x̃`. Clauses 1 and 3
say that the decompositions `D` and `x̃⁻¹ E x̃` through which the Library's normalized
operators (for instance in `NormalizedProductOnStatement`) pass between standard
parabolics are in `P(D.M)`, so that a family multiplicative on `P(D.M)` applies to them.
These facts are elementary and implicit in the source.
