# Iterated directional derivatives along words

Module `Langlands.Analysis.DirectionalDerivativeWord`.

## Definition

`lineDerivWord word h`: for a list `word = [Y₁, …, Y_k]` of vectors of a real normed space `V`
and `h : V → F`, the iterated directional derivative `∂_{Y₁} (∂_{Y₂} (⋯ ∂_{Y_k} h))`, where
`∂_Y g (z) = deriv (fun t => g (z + t • Y)) 0`. It is defined by `List.foldr`, so the empty word
gives `h` (`lineDerivWord_nil`) and `lineDerivWord (Y :: word) h z` is the derivative at `0` of
`t ↦ lineDerivWord word h (z + t • Y)` (`lineDerivWord_cons`, by definition).

This is the Euclidean form of the derivatives along words of Lie algebra elements used for
functions on Lie groups (the derivative `Y ↦ d/dt F(x exp(tY))` composed along a word), read in
an exponential chart.

## Results

- `lineDerivWord_eventuallyEq`: if `h₁ = h₂` near `z`, then
  `lineDerivWord word h₁ = lineDerivWord word h₂` near `z`. Proof by induction on the word;
  the derivative at `0` of `t ↦ g (z + t • Y)` depends only on `g` near `z` (`tendsto_add_smul`).
- `lineDerivWord_ofFn`: if `h` is `C^∞` on an open set `A`, then for `z ∈ A` and
  `v : Fin k → V`, `lineDerivWord (List.ofFn v) h z = iteratedFDeriv ℝ k h z v`. Proof by
  induction on `k`: on `A` the iterated derivative of order `k + 1` is the derivative of the
  iterated derivative of order `k`, and the derivative along `t ↦ z + t • Y` is that derivative
  applied to `Y`.
- `norm_le_of_forall_basis_le`: on a finite-dimensional `V` with basis `b`, a continuous
  `k`-multilinear map `M` with `‖M (b ∘ r)‖ ≤ K` for every tuple `r` of basis indices
  (`0 ≤ K`) has `‖M‖ ≤ (∑ j ‖b.coord j‖)^k · K`. Proof: expand each argument in the basis,
  `|b.repr x j| ≤ ‖b.coord j‖ ‖x‖`, and bound the resulting sum of `k`-fold products.

Together, a bound on all iterated directional derivatives along words of basis vectors gives a
bound on the norm of the iterated Fréchet derivative.
