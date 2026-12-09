# Holomorphy of the normalized Eisenstein series from that of its constant term

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyReduction` proves that the
holomorphy assertion of Theorem II.1.3 of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §II.1) follows from two statements:
- the holomorphy of the normalized constant term (`KPNormalizedConstantTermHolomorphyStatement`);
- the principle of the constant term (`KPEisensteinConstantTermPrincipleStatement`).

The step is the one taken by Kazhdan and Patterson on p. 112: "By the principle of the constant term
these [singularities] are determined by the singularities of the constant term." The module proves
neither of the two statements.

## Statement

`KPEisensteinHolomorphyFromInputs.{u}` is the implication

`KPNormalizedConstantTermHolomorphyStatement.{u} → KPEisensteinConstantTermPrincipleStatement.{u, u} → KPEisensteinHolomorphyStatement.{u}`.

The principle of the constant term is quantified over the universe `w` of the coefficient group of
the cover. It is taken at `w = u`, the universe of the number field `K`, because the cover in
`KPEisensteinHolomorphyStatement` has coefficient group `μ_n(K)`, which lives in that universe.

This implication is derived, not stated in the literature: it records, with the Library's notions,
the sentence of Kazhdan and Patterson quoted above. The first assertion of
`KPEisensteinHolomorphyStatement`, that the root characters are Hecke characters, needs neither
input; it is `kpWeil_exists_isKPRootPowerHeckeCharacter`. The implication is proved by
`kpEisensteinHolomorphyFromInputs`, which applies
`kpEisensteinHolomorphyStatement_of_normalizedConstantTerm`.

## Main results

- `exists_analyticAt_eq_mul_prod_of_meromorphicAt`: a finite product `∏_{p ∈ S} Λ_p(φ_p(x))` of
  meromorphic functions `Λ_p : ℂ → ℂ` composed with maps `φ_p` analytic at `x₀` is, near `x₀`, a
  quotient `a / q` of functions analytic at `x₀`. Precisely, suppose that each `Λ_p` is meromorphic
  at `φ_p(x₀)`, and that the points `x` with `φ_p(x) ≠ φ_p(x₀)` for every `p` accumulate at `x₀`.
  Then there are `a`, `q` analytic at `x₀` such that:
  - `q` is not identically zero near `x₀`;
  - `a = q · ∏_p Λ_p ∘ φ_p` everywhere;
  - `q(x) ≠ 0` wherever every factor `Λ_p` is analytic at `φ_p(x)`;
  - near `x₀`, every factor is analytic wherever `q(x) ≠ 0`.
- `frequently_rootValue_ne`: for `n ≠ 0`, the points `ν ∈ ℂ^r` at which
  `1 + n(ν_i − ν_j) ≠ 1 + n(ν₀_i − ν₀_j)` for all `i < j` accumulate at `ν₀`.
- `kpEisensteinHolomorphyProperties_of_normalizedConstantTerm`: let `D` be restricted-product cocycle
  data with finite coefficients killed by `n`, with `AdeleQuotient K` compact. Assume three things:
  - `KPEisensteinConstantTermPrincipleStatement`;
  - `KPNormalizedConstantTermHolomorphyProperties` for `D`;
  - that for every `ω` with `IsKPEisensteinCharacter` and every `i < j` some Hecke character
    satisfies `IsKPRootPowerHeckeCharacter`.

  Then `KPEisensteinHolomorphyProperties` holds for `D`.
- `kpEisensteinHolomorphyStatement_of_normalizedConstantTerm`: `KPNormalizedConstantTermHolomorphyStatement`
  and `KPEisensteinConstantTermPrincipleStatement` (in the universes `u, u`) imply
  `KPEisensteinHolomorphyStatement`.
- `kpEisensteinHolomorphyFromInputs`: the same implication in the form of the statement
  `KPEisensteinHolomorphyFromInputs`.

## Proof

*The quotient `a / q`.* For each `p ∈ S` write `z_p = φ_p(x₀)`. If `Λ_p` is analytic at `z_p`, put
`N_p = 0`. Otherwise `Λ_p` is meromorphic at `z_p`; by the definition of `MeromorphicAt` some
`(z − z_p)^m Λ_p(z)` is analytic at `z_p`; put `N_p = m + 1`. In both cases
`(z − z_p)^{N_p} Λ_p(z)` is analytic at `z_p`, and `N_p = 0` when `Λ_p` is analytic at `z_p`. Put

`q(x) = ∏_p (φ_p(x) − z_p)^{N_p}` and `a(x) = ∏_p (φ_p(x) − z_p)^{N_p} Λ_p(φ_p(x))`.

Both are finite products of compositions of analytic functions with the `φ_p`, hence analytic at
`x₀`, and `a = q · ∏_p Λ_p ∘ φ_p` by `Finset.prod_mul_distrib`. The function `q` does not vanish
where `φ_p(x) ≠ z_p` for all `p`, and these points accumulate at `x₀`. If every `Λ_p` is analytic
at `φ_p(x)`, then a factor of `q` can vanish only if `φ_p(x) = z_p` with `N_p > 0`. That would make
`Λ_p` analytic at `z_p`, which forces `N_p = 0`. Conversely:
- if `N_p = 0`, then `Λ_p` is analytic at `z_p`, hence on a neighbourhood;
- if `N_p > 0`, then `Λ_p` is analytic on a punctured neighbourhood of `z_p`
  (`MeromorphicAt.eventually_analyticAt`), and a nonzero factor means `φ_p(x) ≠ z_p`.

Pulling these neighbourhoods back along the continuous maps `φ_p` gives the last property.

*The accumulation.* Along the line `t ↦ ν₀ + t v` with `v_k = k`, the difference
`(1 + n(ν_i − ν_j)) − (1 + n(ν₀_i − ν₀_j))` is `n t (i − j)`. It is nonzero for `t ≠ 0` and `i ≠ j`,
and the line tends to `ν₀` as `t → 0` in the punctured plane.

*The reduction.* Fix the data of `KPEisensteinHolomorphyProperties`, with Hecke characters `χ_ij`,
their completed L-functions `Λ_ij`, the continued series `Eis`, `U`, a section `f`, a point `g`, and
`ν₀ ∈ Ω₊` off the `T_α`. The first conjunct (the root characters are Hecke characters) is the third
hypothesis. Each `Λ_ij` is meromorphic on `ℂ` (`HeckeCharacter.IsCompletedLFunction`). So the first
lemma, with `S = {(i, j) : i < j}`, `φ_{ij}(ν) = 1 + n(ν_i − ν_j)` and the second lemma, gives `a`, `q`
with `a / q = ∏_{i<j} Λ_ij(1 + n(ν_i − ν_j))` where `q ≠ 0`.

The normalized constant-term statement gives a neighbourhood `W₁` of `ν₀`. For every `g'` it gives
a function holomorphic on `W₁` that agrees with the normalized constant term at the points of
`W₁ ∩ U` where every factor is analytic. Let `W₂` be a neighbourhood of `ν₀` on which `q(ν) ≠ 0`
implies that every factor is analytic. On `W₁ ∩ W₂` this is the hypothesis of the principle of the
constant term for the scalar `a / q`. The principle then gives a neighbourhood `W` and a family
`H ν g` holomorphic on `W`, with `a / q · Eis ν f g = H ν g` at the points of `W ∩ U` where
`q ≠ 0`. Take `h ν = H ν g`. At a point `ν ∈ W ∩ U` where every factor is analytic we have `q ν ≠ 0`,
so `∏ Λ_ij(1 + n(ν_i − ν_j)) · Eis ν f g = a ν / q ν · Eis ν f g = h ν`.

*The cover of Kazhdan and Patterson.* For the data of `KPEisensteinHolomorphyStatement`:
- `AdeleQuotient K` is compact (`compactSpace_adeleQuotient`);
- the coefficient group `μ_n(K)` is finite;
- the root characters are Hecke characters (`kpWeil_exists_isKPRootPowerHeckeCharacter`).

So the previous theorem applies, with `KPNormalizedConstantTermHolomorphyStatement` supplying the
normalized constant-term input.
