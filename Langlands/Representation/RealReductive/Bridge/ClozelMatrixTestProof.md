# Smooth extension to all matrix entries

`clozelMatrixTest` proves `ClozelMatrixTestStatement` for a linear real reductive group in the single matrix factor `Unit → Mₙ(ℂ)`. It converts the smooth compactly supported bi-finite functions of the exponential charts into tests in the coordinates of `HarrisClozelRealPlaceInputs`, allowing an arbitrary complex scalar.

Write `u(g)` for the matrix entries of `g` and `b` for the real linear map back to the single matrix factor. At the point `u(g₀)`, take the partial logarithm of `g₀⁻¹ b(y)` and project it onto the Lie algebra. This is smooth in a neighbourhood of `u(g₀)`. Compose it with `X ↦ f(g₀ exp X)`. The left inverse identity for `expChart` shows that this local extension takes value `f(g)` at each `u(g)` in the neighbourhood. This uses the same local construction as `harrisNormOneTestFunction`.

Outside the compact image of the topological support, the zero function suffices on an open neighbourhood. To glue the local functions, prescribe at `y` the convex set of all `z` satisfying `f(g) = z` whenever `u(g) = y`. Mathlib's smooth partition of unity theorem `exists_contMDiffMap_forall_mem_convex_of_local` gives one global smooth selection. Multiplying it by the scalar gives the desired extension. Each scaled translate still lies in the original finite-dimensional span, and multiplication preserves compact support on the group.

This proves the coordinate comparison for the test functions used in Clozel (1991), §3.4, printed p. 118, (3.19), source `clozel-1991-selfdual-galois`, SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
