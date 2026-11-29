# Coefficient values along identity carrier maps

Let `M` and `N` be subgroups of a nonarchimedean group `H` that are equal as
sets, presented by identity conjugation in both directions. Let `π` be a
smooth representation of `M`, `z` an unramified character of `M`, and `u₁`,
`u₂` unramified characters of `N` with `u₁(x) z(x) = u₂(x)` for `x ∈ N`.

`conjugateTwistTwistEquiv` is the inducing equivalence from the `u₁`-twist of
the identity conjugate of `π ⊗ z` to the `u₂`-twist of the identity conjugate
of `π`. It is the identity map of the carrier. If `u₁` is trivial,
`conjugateTwistBackEquiv` identifies the identity conjugate back to `M` of the
`u₁`-twist with the original representation, again by the identity map.

`untwist_conjugateTwistTwistEquiv` compares untwisted coefficient values. Take
a coefficient tensor of the `u₁`-twisted conjugate. Transporting it along
`conjugateTwistTwistEquiv` and removing `u₂` gives the same result as
conjugating it back to `M`, transporting along `conjugateTwistBackEquiv`,
removing `z`, and conjugating by the identity to `N`. Every map involved keeps
each vector and each underlying linear functional, so the two composites
agree on pure tensors by definition.

`targetTensorChain_eq` treats the target side. Here `f : N ≃ M`,
`f₁ : L ≃ N` and `e : Q ≃ M` are group isomorphisms, `Q` and `L` are equal
as sets, and `f ∘ f₁` composed with the identity conjugation `Q → L` is `e`.
The characters are `u` on `M`, `b₁` and `b₂` on `L`, and `v` on `Q`, with
`b₁ · (u ∘ f ∘ f₁) = b₂`, `b₁` trivial (stated through the identity
conjugation from `Q`) and `v = u ∘ e`. Start with an
untwisted coefficient tensor `t` of the pullback of `π` to `L`. Insert the
`b₂`-twist with the inverse compact twist equivalence. Transport it to the
`b₁`-twist of the pullback of `π ⊗ u`, and conjugate the values to `Q`.
Identify the result with the `v`-twist of the pullback of `π` along `e`, and
remove the `v`-twist with the direct compact twist equivalence. The result is
the identity conjugate of `t` transported along the untwisted identification
of the iterated pullback with the pullback along `e`. As above, the two sides
agree on pure tensors by definition.

These are internal bookkeeping lemmas for comparing the intrinsic compact
restriction of product-induced coefficient fibres with the dynamic compact
charts. They have no counterpart in the literature.
