# Runge approximation on cubes by truncated Cauchy kernels

Module `Langlands.Analysis.SeveralComplex.CartanCube.Runge`, namespace
`Langlands.Analysis.SeveralComplex.CartanCube`.

Throughout, the coordinate type `σ` is finite (`[Fintype σ]`), except in the elementary lemmas
that do not need it. Functions take values in a complex normed space `V`; the approximation
theorems (`exists_approx_update_univ`, `exists_differentiable_approx_of_pi`,
`exists_differentiable_approx`, `exists_approx_slice`) assume `V` complete.

The form of the Runge approximation theorem used in Cartan's theory of cubes (H. Cartan,
Séminaire Cartan 1951/52, exposé XIX; Gunning–Rossi, *Analytic functions of several complex
variables*, Chapter I.F): holomorphic functions near a cube are uniform limits on the cube of
entire functions, and holomorphic functions near the slice of a cube are uniform limits near the
slice of functions holomorphic near the whole cube. `V` is a complex Banach space.

## Results

- `expKernelAux x = (1 - exp (-x)) / x` (value `1` at `0`), an entire function
  (`differentiable_expKernelAux`, `expKernelAux_of_ne`).
- `truncKernel u T ζ w`, the truncated Cauchy kernel `(1 - exp (-T u (ζ - w))) / (ζ - w)`,
  defined through `expKernelAux` and hence entire in `w` (`differentiable_truncKernel`) and
  jointly continuous (`continuous_truncKernel`).
- `norm_inv_sub_sub_truncKernel_le`: if `ρ ≤ re (u (ζ - w))` with `ρ > 0`, `‖u‖ = 1` and
  `T > 0`, the difference between `(ζ - w)⁻¹` and `truncKernel u T ζ w` has norm at most
  `exp (-T ρ) / ρ`.
- `differentiableOn_kernelIntegral`: let `k : ℂ → ℂ → ℂ` be jointly continuous and entire in its
  second variable, `γ` a continuous path on `[a, b]` (`a ≤ b`), `f` complex differentiable on
  `D` and `W` open, such that replacing the `j`-th coordinate of any `z ∈ W` by a point `γ θ`,
  `θ ∈ [a, b]`, stays in `D`. Then `z ↦ ∫ θ in a..b, k (γ θ) (z j) • f (update z j (γ θ))` is
  complex differentiable on `W`. (Joint continuity of `k` cannot be dropped: otherwise the
  integrand may be non-integrable for some `z`, where the interval integral is zero by
  definition.) The truncated kernels satisfy these requirements (`continuous_truncKernel`).
- `norm_sideIntegral_sub_le`: for a continuous path `γ` on `[a, b]`, `‖u‖ = 1`, `T, ρ > 0`,
  `ρ ≤ re (u (γ θ - z_j))` on `[a, b]`, and `θ ↦ f (update z j (γ θ))` continuous and bounded by
  `M` on `[a, b]`, replacing the Cauchy kernel by the truncated kernel `truncKernel u T` in the
  integral along `γ` changes it by at most `exp (-T ρ) / ρ · M · (b - a)`, where `b - a` is the
  length of the parameter interval.
- `rungeApprox`: the Cauchy integral in the variable `z_j` over the boundary of a rectangle,
  with the kernel truncated on each side in the direction `u` given by the complex conjugate of
  the side's outward unit normal: `u = i` on the bottom side, `u = -i` on the top side, `u = 1`
  on the right side and `u = -1` on the left side. If `f` is complex differentiable on `D`,
  `W` is open, `a.re ≤ b.re`, `a.im ≤ b.im`, and replacing the `j`-th coordinate of any `z ∈ W`
  by a point of the rectangle's boundary stays in `D`, then `rungeApprox f j a b T` is complex
  differentiable on `W` (`differentiableOn_rungeApprox`).
- `exists_approx_update_univ` (**one step of Runge approximation**). Let `O : σ → Set ℂ` be open
  sets, `f` complex differentiable on `univ.pi O`, `Q` a cube with `Q.cthick ρ ⊆ univ.pi O`,
  `ρ > 0`, and `ε > 0`. Then some `g` complex differentiable on
  `univ.pi (Function.update O j univ)` satisfies `‖f z - g z‖ ≤ ε` on `Q.toSet`.
- `exists_differentiable_approx_of_pi`: under the same hypotheses some entire `g` satisfies
  `‖f z - g z‖ ≤ ε` on `Q.toSet`.
- `exists_differentiable_approx` (**Runge approximation on a cube**). If `U` is open,
  `Q.toSet ⊆ U` and `f` is complex differentiable on `U`, then for every `ε > 0` there is an
  entire `g` with `‖f z - g z‖ ≤ ε` for all `z ∈ Q.toSet`.
- `exists_approx_slice` (**Runge approximation from a slice**). If `δ > 0` and `f` is complex
  differentiable on `(Q.slice j t).thick (2δ)`, then for every `ε > 0` there is `g` complex
  differentiable on `Q.thick (2δ)` with `‖f z - g z‖ ≤ ε` on `(Q.slice j t).cthick δ`.

## Proofs

For `ζ` on a side of a rectangle and `w` at distance at least `ρ` inside it, one of the four
directions `u ∈ {1, i, -1, -i}` (the complex conjugate of the side's outward unit normal, so
`i` on the bottom, `-i` on the top, `1` on the right and `-1` on the left) satisfies
`re (u (ζ - w)) ≥ ρ`, so on that side the truncated kernel is within `exp (-T ρ)/ρ` of the
Cauchy kernel. In `exists_approx_update_univ` the rectangle is the `j`-th factor of
`Q.enlarge ρ`; the Cauchy integral formula on a rectangle (`rectIntegral_smul_inv_sub`)
represents `f` on `Q.toSet` by the boundary integral in `z_j`, and `rungeApprox` with `T`
large enough is within `ε` of it (`norm_four_sub_le` adds the four side errors). As the
truncated kernels are entire in `z_j`, `rungeApprox` is holomorphic on the product with the
`j`-th factor replaced by `ℂ`. Applying this step to each coordinate in turn (induction over a
finset of coordinates) gives `exists_differentiable_approx_of_pi`; `exists_differentiable_approx`
reduces to it through a box thickening `Q.thick δ ⊆ U`, which is the product of the open
rectangles `Q.thickFactor δ k`. `exists_approx_slice` applies the one-variable step once, in the cut coordinate `j`, to the cube
`(Q.slice j t).enlarge δ`, whose closed thickening by `δ/2` lies in `(Q.slice j t).thick (2δ)`:
the approximant is holomorphic on the product whose `j`-th factor is `ℂ` and whose other factors
are those of `(Q.slice j t).thick (2δ)`. The slice agrees with `Q` in the coordinates `k ≠ j`, so
this product contains `Q.thick (2δ)`.

The truncated exponential kernel replaces the classical argument that pushes the poles of a
Cauchy kernel to infinity.
