# The Weyl Jacobian on the diagonal torus

Module `Langlands.Representation.RealReductive.UnitaryCartan.TorusJacobian`.

## Setting

`G = productUnitaryGroup ι n p` inside the units of `A = ProductMatrices ι n = ι → M_n(ℂ)`, with
Lie algebra `𝔤 = unitaryLie ι n p`. For angles `θ : TorusAngles ι n` (functions `ι × Fin n → ℝ`),
`t_θ = torusPoint ι n p θ` is the diagonal torus point with entries `e^{iθ(i,a)}`, and
`V(θ) = vandermonde ι n θ = ∏_i ∏_{a<b} (e^{iθ(i,a)} - e^{iθ(i,b)})` (module
`Langlands.Representation.RealReductive.UnitaryCartan`). The Weyl Jacobian
`unitaryWeylJacobian ι n p δ u` of the module
`Langlands.Representation.RealReductive.UnitaryCartan.StableWeylIntegration` is
`|det(1 - Ad(u⁻¹))|` on `𝔤 / 𝔤_δ` when `1 - Ad(u⁻¹)` maps the centralizer Lie algebra
`𝔤_δ` into itself (for instance when `u` commutes with `δ`), and `0` otherwise. For the torus points
below, `t_θ` commutes with `t_{θ₀}` (both are diagonal), so the first case applies.

## Main result

- `unitaryWeylJacobian_torusPoint (hθ₀ : V(θ₀) ≠ 0) θ`:
  `unitaryWeylJacobian ι n p t_{θ₀} t_θ = ‖V(θ)‖ ^ 2`.

This is the classical fact that the Weyl Jacobian `|det(1 - Ad(t⁻¹))|_{𝔤/𝔱}` on a compact
maximal torus is `∏_{α} |1 - α(t)| = |Δ(t)|²`, the product over all roots `α` (Weyl's integration
formula for compact connected Lie groups). For a
regular `θ₀` the centralizer Lie algebra `𝔤_{t_{θ₀}}` is the diagonal Lie algebra, and the roots
evaluated at `t_θ` are `e^{-iθ(i,a)} e^{iθ(i,b)}`, `a ≠ b`.

## Definitions and auxiliary results

- `entrywiseMul m`: the real-linear map `X ↦ (m_{iab} X_{iab})` of `A` (`entrywiseMul_apply`);
  `det_entrywiseMul`: its real determinant is `∏_{i,a,b} |m_{iab}|²`. Proof: transported by the
  linear equivalence `A ≃ (ι → Fin n → Fin n → ℂ)` (`LinearMap.det_conj`), the map is a product
  of maps `LinearMap.pi`, so `LinearMap.det_pi` reduces to multiplication by `m_{iab}` on `ℂ`,
  whose determinant is `Algebra.norm ℝ m_{iab} = |m_{iab}|²` (`Algebra.norm_complex_apply`).
- `diagonalPart`: the real-linear projection `X ↦ (diag(X_{i aa}))_i` onto diagonal tuples
  (`diagonalPart_apply`).
- `unitaryMatrices_torusPoint`, `val_inv_torusPoint`: the matrices of `t_θ` and `t_θ⁻¹` are the
  diagonal matrices of `e^{iθ}` and `e^{-iθ}`; `torusPoint_mem_pointCentralizer`: torus points
  commute.
- `torusTransverseMultiplier θ i a b`: `1` if `a = b`, and `1 - e^{-iθ(i,a)} e^{iθ(i,b)}` otherwise.
- `transverse_add_diagonalPart`: with `T = unitTransverseMap t_θ` (the map
  `X ↦ X - t_θ⁻¹ X t_θ` of `A`, module `UnitaryCartan.WeylJacobianConjugation`) and `q` the
  diagonal projection, `T ∘ (1 - q) + q = entrywiseMul (torusTransverseMultiplier θ)`, by an
  entrywise computation.
- `normSq_torusTransverseMultiplier`: for `a ≠ b`,
  `|1 - e^{-iθ(i,a)} e^{iθ(i,b)}|² = |e^{iθ(i,a)} - e^{iθ(i,b)}|²`, since
  `e^{iθ(i,a)} - e^{iθ(i,b)} = e^{iθ(i,a)}(1 - e^{-iθ(i,a)} e^{iθ(i,b)})` and `|e^{iθ(i,a)}| = 1`.
- `prod_ne_eq_sq_prod_lt`: for `h` symmetric,
  `∏_{a,b} (1 if a = b, else h a b) = (∏_{a<b} h a b)²`.

## Proof of `unitaryWeylJacobian_torusPoint`

Let `u = t_θ`, which lies in the centralizer of `t_{θ₀}`, and `K` the commutant of `t_{θ₀}` in
`A` (`commutantSubmodule`). By `det_mapQ_transverse_sq` (module
`UnitaryCartan.WeylJacobianConjugation`), the square of the determinant `D` of `1 - Ad(u⁻¹)` on
`𝔤 / 𝔤_{t_{θ₀}}` is the determinant of `T = unitTransverseMap u` on `A / K`. Since `V(θ₀) ≠ 0`,
the entries of `θ₀` in each block are distinct modulo `2π`, so `K` is exactly the set of diagonal
tuples (`apply_eq_zero_of_commute_angleMatrices`, module
`Langlands.Representation.RealReductive.UnitaryTorusMass`); thus `diagonalPart` is a projection
onto `K`, and `det_mapQ_eq_det_add_proj` gives `det(T on A/K) = det(T ∘ (1 - q) + q)`. By
`transverse_add_diagonalPart`, `det_entrywiseMul` and `normSq_torusTransverseMultiplier`, this is
`∏_i ∏_{a ≠ b} |e^{iθ(i,a)} - e^{iθ(i,b)}|²`, which by `prod_ne_eq_sq_prod_lt` is
`(∏_i ∏_{a<b} |e^{iθ(i,a)} - e^{iθ(i,b)}|²)² = (‖V(θ)‖²)²`. Hence `D² = (‖V(θ)‖²)²`, so
`|D| = ‖V(θ)‖²`; unfolding `unitaryWeylJacobian` (whose condition holds by
`le_comap_transverse`) gives the result.
