# Constant sign of transported normalized forms on a period neighborhood

Let `f` be a rational regular frame at a point `q₀` of a period neighborhood
and `Ω₀` a Riemann form on the fibre at `q₀`. The normalized form
`N₀ = normalizedRegularForm f Ω₀` is a bilinear form on the regular module `D`.

- `periodTransport_self`, `rationalPeriodTransport_self` and
  `transportedFrame_self`: transport from a point to itself is the identity.
- `normalizedForm_transported_pos` (**constant sign**): suppose that every
  fibre carries a Riemann form for which the normalized form of the
  transported frame is a rational multiple of `N₀`. Then for every point `q`
  the real extension of `N₀` is positive at `(1, 1 · J_q)`, where `J_q` is the
  conjugated complex structure of the transported frame at `q`.

The proof follows the classical argument that a rational multiple of a
positive form which varies continuously cannot change sign. The function
`q ↦ N₀(1, J_q)` is continuous: in the real frame coordinates it is a linear
function of the transported complex structure, which varies continuously by
`continuous_realRegularPeriodHom_transportedFrame`. It never vanishes: at each
`q` the normalized form of the transported frame for its own Riemann form is
`r_q · N₀` and is positive at `(1, 1 · J_q)` by `normalizedRegularForm_positive`,
so `r_q · N₀(1, 1 · J_q) > 0`. It is positive at `q₀`, where the transported
frame is `f` itself. The neighborhood is
connected, so the intermediate value theorem gives positivity everywhere.
