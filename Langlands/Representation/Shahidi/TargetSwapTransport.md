# Shahidi's target induction as a source induction of the exchanged pair

Shahidi's intertwining operator sends `I(s, π₁ ⊗ π₂)`, induced on `GL_(m+n)(F)` from the
parabolic of type `(m, n)`, to `I(-s, π₂ ⊗ π₁)`, induced on the same group from the
parabolic of type `(n, m)`. In the Library (module `Shahidi/Induction`) the target is
induced from the rank transport of the shape `twoBlocks n m`. The source induction of the
exchanged pair `(π₂, π₁)` lives on `GL_(n+m)(F)` instead.

This module identifies the two. Precomposition with `swapRank m n` sends a vector `f` of
the target induction to the function `x ↦ f(swapRank x)` on `GL_(n+m)(F)`, a vector of the
source induction of the exchanged pair at `-s`.

## Results

- `shahidiSwapInducing_apply`: the inducing representation of the exchanged pair at
  `-s`. For `g` in the standard parabolic of type `(n, m)` with diagonal blocks
  `g₁ ∈ GL_n` and `g₂ ∈ GL_m`, it acts by
  `|det g₁|^((m-s)/2) |det g₂|^((s-n)/2) (π₂(g₁) ⊗ π₁(g₂))`.
- `shahidiTargetSwapFunction` with `shahidiTargetSwapFunction_covariant` and
  `shahidiTargetSwapFunction_stabilizer`: the transported function is covariant for the
  source induction of the exchanged pair, and has an open right stabilizer.
- `shahidiTargetSwap`: the resulting linear map, with `shahidiTargetSwap_eval`
  (evaluation), `shahidiTargetSwap_equivariant` (the action of `swapRank g` on the target
  corresponds to the action of `g` on the source of the exchanged pair) and
  `shahidiTargetSwap_injective`.

## Origin

The identification is a change of coordinates on the group. It lets results proved for
the source induction, such as the Jacquet functionals of the exchanged pair, be applied to
the target of Shahidi's operator (Shahidi 1984, printed page 72).
