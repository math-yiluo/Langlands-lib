# Uniform bounds from a finite-dimensional radial span

`FiniteRadialSpanStatement` concerns a family of functions `c i a y` indexed by `i`, continuous in a group argument `y`, with radial parameter `a` in an arbitrary set. Assume all functions `a ↦ c i a y`, allowing both `i` and `y` to vary, span a finite-dimensional complex vector space.

Take maps `r` and `t` from a space `Q` with a finite measure into the radial parameter set and the group, respectively. Suppose `t` takes values in a compact set. For each `i` and right multiplier `u`, assume the absolute value of `c i (r x) (t x * u)` is bounded by a constant plus the absolute value of a continuous square-integrable function of `x`. Both can depend on `i` and `u`.

There is a single continuous real function `g` on `Q` with integrable square and values at least one such that for every `i` and compact set `T` in the group, a nonnegative multiple of `g x` bounds `‖c i (r x) y‖` for all `x` and all `y ∈ T`. There is no regularity requirement on the two maps.

The intended application is to a family of constant terms evaluated on representatives with a compact factor. In the dual of the radial span, evaluation at `r x` is detected by the original generators. Right translation moves any fixed group argument to any generator's argument. The compactness argument of `RadialMajorantStatement` thus gives a common majorant of evaluation norms. Continuity in the group variable then gives the conclusion on each compact set.
