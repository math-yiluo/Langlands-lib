# Joint transports with coefficients that are entire combinations

This module extends the holomorphy of joint transports in `JointTransportDifferentiable` to coefficients `c t ∈ W` that move with the parameter. The case in view is the finite-place factor of the block-swap constant term. There, on a flat family of sections and at a fixed point, the value of the numerator `P.num` of a presentation of the normalized operator, on the balanced parameter line, is a finite combination of fixed vectors with entire coefficients (the flat-family clause of `ShahidiFlatNormalizedComparisonStatement`). These numerator values, not the normalized operators themselves (which can have poles), enter the joint transport through linear maps `Λ j`.

## Definition

- `IsEntireCombination x`: a family `x : ℂ → M` in a complex vector space is an entire combination if `x z = ∑_{k < d} h_k(z) • w_k` for finitely many fixed vectors `w_k` and entire functions `h_k`.

## Results

- `IsEntireCombination.map`: the image of an entire combination under a fixed linear map is an entire combination.
- `IsEntireCombination.tprod`: if `x i` is an entire combination in `M i` for each index `i` of a finite type, then `z ↦ ⨂_i x i z` is an entire combination in `⨂_i M i`.
- `differentiable_jointTransport_of_isEntireCombination`: if the exponents `s t` are holomorphic, the family `Z` has holomorphic compact pictures (`HasHolomorphicCompactPictures s Z`) and `c` is an entire combination, then `t ↦ jointTransport (s t) Θ (c t ⊗ ⨂_i Z t i) g` is holomorphic.
- `differentiable_sum_jointTransport_of_isEntireCombination`: for holomorphic exponents `s t`, linear maps `Λ j : ⨂_v M v → W`, entire combinations `Y j v` in `M v` and families `Z j` with holomorphic compact pictures at the exponents `s t`, `t ↦ ∑_j jointTransport (s t) Θ (Λ j (⨂_v Y j v t) ⊗ ⨂_i Z j t i) g` is holomorphic.

## Proofs

`map` applies the linear map term by term. `tprod` expands the pure tensor of the sums by multilinearity (`MultilinearMap.map_sum`, `MultilinearMap.map_smul_univ`). The result is a sum over the multi-indices `e : ∀ i, Fin (d i)` of the products `∏_i h_{i, e i}(z)` times the fixed tensors `⨂_i w_{i, e i}`. The multi-indices are renumbered by `Fintype.equivFin`.

`differentiable_jointTransport_of_isEntireCombination` writes `c t ⊗ X` as `∑_k h_k(t) • (w_k ⊗ X)` and uses linearity of the joint transport and of evaluation at `g`. Each term is an entire function times a joint transport with the fixed coefficient `w_k`, which is holomorphic by `differentiable_jointTransport_tmul_tprod`. The last result combines `tprod`, `map` and the previous result for each `j`, and sums.
