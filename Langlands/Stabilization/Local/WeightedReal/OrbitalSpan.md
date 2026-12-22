# Descent of orbital functionals to the span of orbital integrals

Module `Langlands.Stabilization.Local.WeightedReal.OrbitalSpan`.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3 (printed p. 474). There `D_orb(M̃(ℝ), ω)` is the space of distributions
on `C_c^∞(M̃(ℝ))` spanned by the orbital integrals of the elements
`γ ∈ M̃(ℝ)`, and the weighted orbital integrals `J^{G̃}_{M̃}(γ, f)`, first
defined for elements `γ`, are then defined for `γ` in
`D_orb(M̃(ℝ), ω) ⊗ Mes(M(ℝ))*`. Defining a linear map on the span from its
values on the spanning orbital integrals needs that every linear relation
between orbital integrals is also satisfied by the values. This module
isolates that algebraic step.

## Contents

- `orbitalSpan O`: the complex span `Submodule.span ℂ (Set.range O)` of a
  family `O : T → P` in a complex vector space `P`. For a family of orbital
  integrals indexed by points with chosen measures, it is `D_orb`.
- `mem_orbitalSpan O t`: `O t` lies in `orbitalSpan O`.
- `SpanDescentStatement r O J`, for an index type `T`, a relation `r` on `T`,
  and families `O : T → P`, `J : T → Q` of complex vector spaces. Its
  hypotheses:
  1. `r` is an equivalence relation;
  2. for `r t s` there is one scalar `c` with `O s = c • O t` and
     `J s = c • J t`;
  3. for every finite set `s` of pairwise non-related indices and every
     coefficient family `a`, if `∑_{t ∈ s} a t • O t = 0` then every term
     `a t • O t` is zero;
  4. `O t = 0` implies `J t = 0`.

  Its conclusion: there is exactly one linear map
  `L : orbitalSpan O →ₗ[ℂ] Q` with `L (O t) = J t` for every `t`.

For orbital integrals, `r` is conjugacy of the points. Then condition 2 is
the conjugation law of orbital integrals, with the scalar given by the
character `ω` and by the change of the Haar measures. Condition 3 is the
linear independence of orbital integrals on distinct conjugacy classes.
The module `Langlands.Stabilization.Local.WeightedReal.OrbitalIndependence`
states that independence for twisted spaces.

## Provenance

The statement is the elementary linear algebra behind the phrase "on peut
définir `J(γ, f)` pour `γ ∈ D_orb ⊗ Mes(M(ℝ))*`" in MW V.1.3. The source
does not state it as a separate result. Conditions 2–4 are what that
definition uses about orbital integrals.
