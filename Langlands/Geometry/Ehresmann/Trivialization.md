# Ehresmann's fibration theorem for maps with a fibred atlas

This module proves Ehresmann's fibration theorem, in a relative form that keeps
track of a closed subset, for a map `π : M → E` to a finite-dimensional real
normed space `E` given by a fibred atlas (`IsFibredAtlas`, in
`Langlands.Geometry.Ehresmann.FibredAtlas`). The source is P. W. Michor,
*Topics in Differential Geometry* (Graduate Studies in Mathematics 93, AMS,
2008), Lemma 17.2. A proper surjective submersion over a connected base is a
fibre bundle with a single model fibre. The proof follows Michor's construction
by flowing along lifts of the constant vector fields on the base, with the
direction as a parameter.

## Statements

Let `M` be a Hausdorff space, `E` and `F` finite-dimensional real normed spaces,
`π : M → E`, `D ⊆ M` closed, and `A` a fibred atlas for `π` adapted to `D`, with
values in `E × F`. Let `Ω ⊆ M` be a set covered by the chart sources and
containing each of them (so `Ω` is their union, and `π` only matters on `Ω`).
Let `e₀ ∈ E` and `r > 0` be such that `Ω ∩ π⁻¹(closedBall e₀ r)` is compact.

- `IsFibredAtlas.exists_trivialization` gives a radius `0 < ε ≤ r` and a homeomorphism
  `Φ : Ω ∩ π⁻¹(ball e₀ ε) ≃ₜ ball e₀ ε × (Ω ∩ π⁻¹{e₀})` whose first component
  is `π`, such that `x ∈ D` if and only if the second component of `Φ x` is in
  `D`.
- `IsFibredAtlas.exists_trivialization_compl` gives a radius `0 < ε ≤ r` and a
  homeomorphism `Ω ∩ π⁻¹(ball e₀ ε) ∩ Dᶜ ≃ₜ ball e₀ ε × (Ω ∩ π⁻¹{e₀} ∩ Dᶜ)`
  whose first component is `π`. It is the restriction of the previous one.

The properness hypothesis is only needed over one closed ball, and `π` need not
be surjective (the fibre over `e₀` may be empty). Allowing `Ω` smaller than `M`
lets `π` be given only on part of a space, for example as a chart of the base
composed with a projection, defined over the chart's domain.

Two lemmas about integral curves `γ` of the lifted field `liftVectorField T`
with parameter `w` on `[a, b]` (for a finite family `T` of chart bumps) are
proved first:

- `proj_eq_of_isIntegralCurveOn`: `π (γ t) = π (γ t₀) + (t - t₀) • w`. The
  first coordinate of the lifted field is `w` (`liftField_fst`), so
  `t ↦ π (γ t) - t • w` has derivative zero within `[a, b]` and is constant
  (Mathlib's `constant_of_has_deriv_right_zero`).
- `mem_of_isIntegralCurveOn`: if `γ` meets `D` at one time of `[a, b]`, it stays
  in `D` on `[a, b]`. The set of such times is closed in `[a, b]` since `D` is
  closed, and relatively open: in an adapted chart `φ` around a point `γ s` of
  `D`, the line `s' ↦ ((φ (γ s)).1 + (s' - s) • w, 0)` solves the same
  differential equation near `s`, because at points of `D` the lifted field is
  `(w, 0)` (`liftField_fst`, `liftField_snd_of_mem`); by local uniqueness
  (`eventuallyEq_of_lipschitzOnWith`) it agrees with `φ ∘ γ` near `s`, so `γ`
  stays in `D` near `s`.

`IsFibredAtlas.continuousAt_proj`: `π` is continuous at the points of the chart
sources, since it is the first coordinate of the charts.

## Proof of `exists_trivialization`

Let `K = Ω ∩ π⁻¹(closedBall e₀ r)`. A finite family `T` of chart bumps has positive
sum on `K` (`exists_finset_chartBump`), so `K` lies in the domain of the lifted
field `V = liftVectorField T`. The flow over compact sets (`exists_flow`, with
the closed unit ball of `E` as the set of parameters) gives `ε₁ > 0` and a flow
`Fl w y t` for `y ∈ K`, `‖w‖ ≤ 1` and `|t| ≤ ε₁`, continuous in all variables.
Put `ε = min ε₁ r`. The integral curves stay in the domain of `V`, which lies in
the union of the chart sources, so the flow stays in `Ω`. For `y ∈ K` and
`‖w‖ ≤ 1`:

- `π (Fl w y ε) = π y + ε • w` (by `proj_eq_of_isIntegralCurveOn`);
- if `Fl w y ε ∈ K`, then `Fl (-w) (Fl w y ε) ε = y`: the field is odd in the
  parameter (`liftField_neg`), so the reversed curve `s ↦ Fl w y (ε - s)` is an
  integral curve with parameter `-w` (`IsIntegralCurveOn.comp_sub`) through
  `Fl w y ε` at time `0`, and agrees with `Fl (-w) (Fl w y ε)` on
  `[ε - ε₁, ε₁]` by uniqueness (`IsIntegralCurveOn.eqOn`);
- if `Fl w y ε ∈ K`, then `y ∈ D ↔ Fl w y ε ∈ D` (by
  `mem_of_isIntegralCurveOn` for the curve and for the reversed one).

The trivialization and its inverse are
`Φ x = (π x, Fl (ε⁻¹ • (e₀ - π x)) x ε)` and
`Ψ (b, y) = Fl (ε⁻¹ • (b - e₀)) y ε`. The parameters have norm less than `1`
because `π x` and `b` lie in `ball e₀ ε`; by the first point `Φ x` lies over
`e₀` and `Ψ (b, y)` over `b`, and all points involved lie in `K` since
`ε ≤ r`. Since `ε⁻¹ • (π x - e₀) = -(ε⁻¹ • (e₀ - π x))`, the second point gives
`Ψ ∘ Φ = id` and `Φ ∘ Ψ = id`. Both maps are continuous because the flow is
continuous on `K × closedBall 0 1 × [-ε₁, ε₁]` and `π` is continuous on `Ω`. The third
point says that `Φ` respects `D`.

In Michor's proof the base is a chart `u : U → ℝᵐ` and `ϕ(x, y) = Fl^{η_x}_1(y)`,
where `η_x` lifts the field `ξ_x` with `u(Fl^{ξ_x}_t(u⁻¹ z)) = z + t·u(x)`; the
map `Ψ` above is the same construction centred at `e₀`, with time `ε` in place
of `1` and only short-time flows, which properness over `closedBall e₀ r`
provides uniformly.
