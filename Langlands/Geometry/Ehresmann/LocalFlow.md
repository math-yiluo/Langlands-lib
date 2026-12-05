# Local flows of parametrized differential equations

This module collects the Euclidean facts about ordinary differential equations
used in the proof of Ehresmann's fibration theorem
(`Langlands.Geometry.Ehresmann.Trivialization`). Throughout, `H` and `P` are
complete real normed spaces, and a parametrized vector field is a map
`f : H × P → H`, the second argument being the parameter.

- `exists_flow_mem_closedBall` turns Mathlib's Picard–Lindelöf hypothesis
  `IsPicardLindelof f t₀ x₀ a r L K` into one solution `α x` for each initial
  value `x` in the closed ball of radius `r` around `x₀`: it takes the value
  `x` at `t₀`, stays in the closed ball of radius `a`, solves `x' = f t x` on
  `[tmin, tmax]` (one-sided derivatives at the end points), and the map
  `(x, t) ↦ α x t` is jointly continuous. The solutions are the fixed points
  of Mathlib's Picard iteration (`FunSpace.exists_isFixedPt_next`), and joint
  continuity comes from the Lipschitz dependence of these fixed points on the
  initial value. The proof follows the proofs of Mathlib's
  `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith`
  and `IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn`
  (in `Mathlib.Analysis.ODE.ExistUnique`), and adds the bound on the values
  (`FunSpace.compProj_mem_closedBall`), which those statements do not record.

- `exists_local_flow` is the flow of a parametrized field near a point `q₀`
  where `f` is `C¹`: there are `ε > 0`, `r > 0` and curves `α q`, for `q` in the
  closed ball of radius `r` around `q₀`, with `α q 0 = q.1`, values in a given
  neighbourhood `U` of `q₀.1`, derivative `f (α q t, q.2)` on `[-ε, ε]`, and
  `(q, t) ↦ α q t` jointly continuous on the ball times `[-ε, ε]`. The
  parameter is made a variable with zero derivative in the `C¹` product
  field `q ↦ (f q, 0)` on `H × P`. The proof adapts the estimates from
  Mathlib's `IsPicardLindelof.of_contDiffAt_one` on a ball whose first
  projection lies in `U`. It uses `IsPicardLindelof.of_time_independent`
  with these local bounds and takes the first component of the resulting
  flow. The bound on the solution values keeps this component in `U`.

- `exists_lipschitzOnWith_slice`: if `f` is `C¹` at `q₀`, then
  `z ↦ f (z, q₀.2)` is Lipschitz on a neighbourhood of `q₀.1`.

- `eventuallyEq_of_lipschitzOnWith` is local uniqueness: two curves that agree
  at a time `t` of `[a, b]` and near `t` solve the same autonomous equation
  `z' = F z` within `[a, b]`, with values in a set on which `F` is Lipschitz,
  agree near `t` in `[a, b]`. It follows from Mathlib's
  `ODE_solution_unique_of_mem_Icc_right` and `ODE_solution_unique_of_mem_Icc_left`
  on small intervals to the right and to the left of `t`.

These are the local existence, continuous dependence and uniqueness theorems for
ordinary differential equations, in the form used here; the proofs are built on
Mathlib's Picard–Lindelöf theory in `Mathlib.Analysis.ODE`.
