# Square-mean differentiation on a compact Harris quotient

The Harris matrix group is defined for all `n : ℕ`. For `n ≥ 1` its distinguished factor is `U(n−1,1)` with `K₁ = U(n−1) × U(1)`. It is noncompact for `n ≥ 2`. The other factors are `U(n)`, and all factors are trivial for `n = 0`.

Let `f` be smooth on the compact left quotient by `Δ`, let `L` be a square-integrable quotient realization, and let `π` differentiate right translations on smooth functions. `harrisUnitaryExponentialDerivative L π f` is the continuous real-linear map sending a tangent vector in the real Lie model to the square-integrable class of its Lie action on `f`. `hasFDerivAt_harrisUnitaryExp_rightAction` identifies this map as the Fréchet derivative at zero of the orbit map in exponential coordinates. `hasDerivAt_harrisUnitary_rightAction` proves that along every curve through the identity with ambient matrix derivative `X`, the derivative in `L²` is `L.smoothEmbedding (π X f)`.

## Proof

`tendsto_rightAction_slope` gives the derivative along each real one-parameter subgroup at zero. The group law translates this derivative to any time on the subgroup. Write `D` for the continuous real-linear derivative map. The translates `R(exp Y) ∘ D` are continuous in operator norm as a function of `Y` because their domain is finite-dimensional and the regular action has continuous orbit maps. The mean-value bound along `s ↦ exp(s Y)` now bounds the remainder after subtracting `D Y` by `ε ‖Y‖` for all sufficiently small `Y`.

For a tangent curve, the ambient local logarithm has derivative the identity at the identity matrix by `hasFDerivAt_expSymm_one`. Its projection to the real Lie model fixes the tangent vector, and exponentiating this projected logarithm recovers the curve near zero. The chain rule gives the square-mean derivative.
