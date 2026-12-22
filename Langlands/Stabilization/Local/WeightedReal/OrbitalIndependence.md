# Independence of orbital functionals on distinct conjugacy classes

Module `Langlands.Stabilization.Local.WeightedReal.OrbitalIndependence`.

## Source and role

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3 (printed p. 474), define `J^{G̃}_{M̃}(γ, f)` for `γ` in the span
`D_orb(M̃(ℝ), ω)` of the orbital integrals. That definition needs every
linear relation between orbital integrals to come from relations between
orbital integrals of conjugate points. This module states the
independence of orbital functionals attached to pairwise non-conjugate
points. Together with the conjugation law it gives the hypotheses of
`SpanDescentStatement` in
`Langlands.Stabilization.Local.WeightedReal.OrbitalSpan`.

## Statement

`OrbitalIndependenceStatement B H ev p O` has these data:

- a twisted space `B : TwistedSpace M X` of a topological group `M` on a
  topological space `X`, with twisted conjugation `B.conj y q = y⁻¹ q y`;
- a subgroup `H` of `M`, whose conjugation defines the classes
  `{q | B.IsConjugate H (p t) q}`;
- a complex vector space `V` of tests, read as functions on `X` by
  `ev : V → X → ℂ`;
- an index type `T`, points `p : T → X`, and linear forms
  `O : T → V →ₗ[ℂ] ℂ`.

Its hypotheses:

1. `B.IsTopological`: the left and right actions are jointly continuous and
   open in the group variable;
2. every class `{q | B.IsConjugate H (p t) q}` is locally closed in `X`;
3. support: `O t f = 0` whenever `ev f` vanishes on the class of `p t`;
4. detection near the point: if `O t ≠ 0`, then every neighbourhood `U` of
   `p t` contains the support of some test `f` with `O t f ≠ 0`.

Its conclusion: for every finite set `s` of indices whose points are
pairwise non-conjugate under `H`, and all coefficients `a : T → ℂ`, the
vanishing of `∑_{t ∈ s} a t • O t` implies `a t • O t = 0` for each
`t ∈ s`.

## Scope

For an orbital integral `f ↦ ∫_{H_γ\H} ω(x) f(x⁻¹ γ x) dx` the support
condition holds because the integrand only sees the values of `f` on the
class. Detection near the point is the nonvanishing of the integral on
tests concentrated near `γ` whenever the integral is not identically zero.
Local closedness of the classes is a hypothesis. The statement does not
prove it for real groups.

## Provenance

Derived. MW use the independence of orbital integrals on distinct classes
implicitly in V.1.3. The hypotheses above are the properties of orbital
integrals that the closure-order argument uses.
