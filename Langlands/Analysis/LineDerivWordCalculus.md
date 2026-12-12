# Calculus of iterated directional derivatives along words

Module `Langlands.Analysis.LineDerivWordCalculus`.

For a function `h : V → F` between real normed spaces and a word `[Y₁, …, Yₙ]` of vectors of
`V`, `lineDerivWord word h z` is the iterated directional derivative
`∂(Y₁) ⋯ ∂(Yₙ) h (z)` (module `Langlands.Analysis.DirectionalDerivativeWord`). This module
collects its rules of calculus and the norm bounds used for the Schwartz bounds of the invariant
integral (Wallach 1988, 7.4.10, printed pp. 249–250).

## Rules

- `lineDerivWord_append`: concatenating words composes the iterated derivatives.
- `lineDerivWord_singleton_of_differentiableAt`: for `g` differentiable at `z`,
  `∂(Y) g (z) = Dg(z) Y`.
- `contDiffOn_lineDerivWord`: on an open set where `h` is smooth, the iterated directional
  derivatives are smooth.
- `lineDerivWord_pair_comm`, `lineDerivWord_perm`: on an open set where `h` is smooth, the
  iterated derivative depends on the word only up to permutation (symmetry of second
  derivatives).
- `lineDerivWord_comp_affine`: for a linear map `T`,
  `∂(u)(h ∘ (c + T ·))(z) = ∂(T u) h (c + T z)`, where `T u` applies `T` to every letter.
- `lineDerivWord_map_inl`, `lineDerivWord_map_inr`, `lineDerivWord_inl_append_inr`: on a
  product `V × W`, derivatives along vectors `(u, 0)` and `(0, v)` are derivatives of the slices;
  along `(u, 0)` after `(0, v)` they are the mixed derivatives
  `∂(us)(e ↦ ∂(vs)(a ↦ Θ(e, a))(q₂))(q₁)`.

## Bounds

- `norm_lineDerivWord_le`: on an open set of smoothness,
  `‖∂(Y₁ ⋯ Yₙ) h (z)‖ ≤ ‖Dⁿh(z)‖ ∏ ‖Yᵢ‖`.
- `norm_iteratedFDeriv_comp_affine_le`: `‖Dᵏ(h ∘ (c + T ·))(z)‖ ≤ ‖Dᵏh(c + T z)‖ ‖T‖ᵏ`.
- `map_prod_basis_perm`: a word of basis vectors of `V × W` (from bases `bV`, `bW`) is a
  permutation of the word listing first its vectors of `V`, then those of `W`.
- `norm_iteratedFDeriv_prod_le_of_basis`: let `V`, `W` be finite-dimensional, `Θ` smooth on an
  open set containing `p`, and `K ≥ 0`. If for every word `q` of length `k` of basis indices of
  `V × W` the mixed slice derivative `‖∂(q_V)(e ↦ ∂(q_W)(a ↦ Θ(e, a))(p₂))(p₁)‖` is at most `K`,
  where `q_V` and `q_W` are the words of corresponding basis vectors of `V` and of `W`, then
  `‖DᵏΘ(p)‖ ≤ Mᵏ K`, with `M` the sum of the norms of the coordinate functionals of the product
  basis.
- `norm_lineDerivWord_mul_comp_affine_le` (Leibniz bound): for `g(z) = K₀ · φ(z) · Θ(c + T z)`
  with `φ` smooth and `Θ` smooth on an open set containing `c`, and a word of length `n`,

  `‖∂(Y₁ ⋯ Yₙ) g (0)‖ ≤ ‖K₀‖ (∏ ‖Yᵢ‖) ∑_{i ≤ n} (n choose i) ‖Dⁱφ(0)‖ ‖T‖^{n−i} M^{n−i}
    ∑_q ‖∂(q_V)(e ↦ ∂(q_W)(a ↦ Θ(e, a))(c₂))(c₁)‖`,

  with `q` over the words of length `n − i` of basis indices of `V × W`.

## Proof

The basis bound reduces, by expanding the arguments of the multilinear map `DᵏΘ(p)` in the
product basis (`norm_le_of_forall_basis_le`, which produces the factor `Mᵏ`), to the values of
`DᵏΘ(p)` on words of basis vectors. Such a value is an iterated directional derivative
(`lineDerivWord_ofFn`); reordered by `lineDerivWord_perm` and `map_prod_basis_perm` so that the
vectors of `W` come first, it is a mixed slice derivative by `lineDerivWord_inl_append_inr`, at
most `K` by hypothesis.

For the Leibniz bound, the directional derivative at `0` is bounded by the norm of the `n`-th
derivative of `φ · Θ(c + T ·)` times `∏ ‖Yᵢ‖` (`lineDerivWord_ofFn`,
`ContinuousMultilinearMap.le_opNorm`). The Leibniz rule for iterated derivatives
(`norm_iteratedFDerivWithin_mul_le`) bounds this by
`∑_i (n choose i) ‖Dⁱφ(0)‖ ‖D^{n−i}(Θ(c + T ·))(0)‖`; the affine bound gives
`‖D^{n−i}(Θ(c + T ·))(0)‖ ≤ ‖T‖^{n−i} ‖D^{n−i}Θ(c)‖`, and the basis bound with `K` the sum over
`q` of the mixed slice derivatives finishes.
