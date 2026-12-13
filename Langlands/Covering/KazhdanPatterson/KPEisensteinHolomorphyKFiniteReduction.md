# Passing from the normalized constant term to the Eisenstein series

The theorem `kpEisensteinHolomorphyKFiniteFromInputs` proves the implication
`KPEisensteinHolomorphyKFiniteFromInputs`. Its hypotheses are
`KPNormalizedConstantTermHolomorphyKFiniteStatement` and
`KPEisensteinConstantTermPrincipleKFiniteStatement`, with coefficient groups for the
principle in the universe of the number field. Its conclusion is
`KPEisensteinHolomorphyKFiniteStatement`.

The argument for `KPEisensteinHolomorphyKFiniteStatement` follows the principle of the
constant term used by Kazhdan and Patterson, *Metaplectic forms*, §II.1, proof of
Theorem II.1.3, pp. 112–113. The analytic part uses two lemmas from
`KPEisensteinHolomorphyReduction`.

## Local scalar

Fix a compact-finite section `f` and a point `ν₀` satisfying the closed chamber and root
conditions. For each positive root `(i,j)` the affine map `ν ↦ 1 + n(νᵢ − νⱼ)` is analytic
and arbitrarily close to `ν₀` all these maps simultaneously differ from their values at `ν₀`
(`frequently_rootValue_ne`). By `exists_analyticAt_eq_mul_prod_of_meromorphicAt` applied
to the meromorphic completed L-functions, the normalizing product is `a/q` wherever
`q ≠ 0`, for `a` and `q` analytic at `ν₀` and `q` nonzero arbitrarily close to `ν₀`.
Two features of this representation matter here.

* On a sufficiently small neighbourhood, `q ≠ 0` implies analyticity of each L-function
  at the corresponding argument. This permits the use of normalized constant term holomorphy.
* Wherever all factors are analytic at their arguments, `q ≠ 0`. This gives the full
  agreement required after applying the constant term principle.

## Transfer and specialization

`kpEisensteinHolomorphyKFiniteProperties_of_normalizedConstantTerm` intersects the first
neighbourhood with the one supplied by `KPNormalizedConstantTermHolomorphyKFiniteProperties`.
Both are independent of the evaluation point `g` of the constant term. On this intersection
and the continuation domain `U`, the quotient times the constant term agrees, where `q ≠ 0`,
with the supplied holomorphic functions. `KPEisensteinConstantTermPrincipleKFiniteStatement`
therefore gives a family `H` extending `a/q` times the series. Evaluating at `g` and using the
second feature of `q` gives the desired scalar extension. Each invocation uses the original
section `f` with its finiteness hypothesis. No translation or intertwining of `f` is needed.

`kpEisensteinHolomorphyKFiniteStatement_of_normalizedConstantTerm` specializes this argument
to the number field cover. Compactness of the additive adele quotient comes from
`compactSpace_adeleQuotient`. The first conjunct, existence of each root Hecke character,
follows from `kpWeil_exists_isKPRootPowerHeckeCharacter` since `i < j` implies `i ≠ j`.
