# Flows of parametrized vector fields given in charts

This module develops just enough of the theory of flows of vector fields on a
topological space `M` with charts to prove Ehresmann's fibration theorem
(`Langlands.Geometry.Ehresmann.Trivialization`). It works with charts directly
and does not use Mathlib's manifolds: the joint continuity of a flow in the
initial point, the parameter and the time is taken from the Euclidean results of
`Langlands.Geometry.Ehresmann.LocalFlow`.

## Vector fields in charts

`ChartVectorField M H P` is a vector field on an open subset `domain` of `M`,
depending on a parameter in the real normed space `P`, described in each chart
`φ` of a set `atlas` of charts `M → H` by a map `field φ : H × P → H`. The
fields are required to be `C¹` jointly in the point and the parameter at the
points of the domain in the chart's source (`contDiffAt`), every point of the
domain lies in the source of a chart of the atlas (`exists_mem_atlas`), and the
local descriptions are related by the derivatives of the transition maps
(`compat`): at a point `x` of the domain in the sources of `φ` and `ψ`, the
derivative of `ψ ∘ φ⁻¹` at `φ x` sends `field φ (φ x, v)` to `field ψ (ψ x, v)`.
This is the usual description of a vector field by its local representatives,
with a parameter added.

`IsIntegralCurveOn v γ a b` says that `γ` is an integral curve of the field
with parameter `v` on `[a, b]`: `γ` is continuous on `[a, b]`, stays in the
domain, and in every chart of the atlas whose source contains `γ t` the local
expression `φ ∘ γ` has derivative `field φ (φ (γ t), v)` at `t` within `[a, b]`.

- `isIntegralCurveOn_of_exists`: by the compatibility condition, it suffices to
  check the derivative in one chart at each time.
- `IsIntegralCurveOn.mono` restricts an integral curve to a subinterval.
- `IsIntegralCurveOn.comp_sub`: if the field with parameter `w` is the negative
  of the field with parameter `v`, then `s ↦ γ (c - s)` is an integral curve
  with parameter `w` on `[c - b, c - a]`.
- `IsIntegralCurveOn.eqOn` (uniqueness): if `M` is Hausdorff, two integral
  curves with the same parameter on `[a, b]` that agree at one time agree on
  `[a, b]`. The set of times where they agree is closed in `[a, b]` (`M` is
  Hausdorff) and, by local uniqueness in a chart
  (`eventuallyEq_of_lipschitzOnWith`), relatively open; so it is all of
  `[a, b]` by connectedness (`Icc_subset_of_isClosed_of_mem_nhdsWithin`).

## Flows over compact sets

A `FlowBox` is a chart of the atlas together with a local flow of the field in
that chart (from `exists_local_flow`), for initial data in a closed ball of
`H × P` and times in `[-ε, ε]`; its curves (`FlowBox.curve`) are integral curves
(`FlowBox.isIntegralCurveOn`). Every point of the domain, with every parameter,
lies in the open set of initial data of some flow box (`exists_flowBox`).

`exists_flow` is the flow over compact sets: if `M` is Hausdorff, `H` and `P`
are complete, `K` is a compact subset of the domain and `C` a compact set of
parameters, there are `ε > 0` and `Fl : P → M → ℝ → M` such that for `x ∈ K` and
`v ∈ C` the curve `Fl v x` starts at `x` and is an integral curve with parameter
`v` on `[-ε, ε]`, and `(x, v, t) ↦ Fl v x t` is continuous on
`K × C × [-ε, ε]`. Finitely many flow boxes cover `K × C`; `ε` is the smallest
of their time bounds, and `Fl v x` is the curve of any flow box containing
`(x, v)`. By uniqueness, the curves of two flow boxes containing `(x, v)` agree
on `[-ε, ε]`, so `Fl` agrees near each point with the curves of one flow box,
which are continuous.

This is the local part of the standard construction of the flow of a vector
field (for example P. W. Michor, *Topics in Differential Geometry*, Section 3),
with a parameter and for times uniform over a compact set.
