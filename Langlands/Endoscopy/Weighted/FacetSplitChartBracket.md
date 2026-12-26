# One integral structure constant for the word vectors of two pinned groups

Module `Langlands.Endoscopy.Weighted.FacetSplitChartBracket`.

Charts built from words (`Chart.FromWords`, module `Langlands.Endoscopy.Weighted.FacetChart`;
`SplitChart.FromWords`, module `Langlands.Endoscopy.Weighted.FacetSplitChart`) have root vectors
`X_a = Ad(n_{w(a)}) e_{s(a)}`: the image of the pinned simple root vector of the start
`s(a)` of the word of `a` under the product of the simple lifts along the word `w(a)`. The
module transfers the integral structure constants of the module
`Langlands.Endoscopy.Weighted.FacetSplitBracket` from Weyl words of a pinning to such word
vectors, for two pinned groups `p` (over a field `K`) and `p'` (over a field `K'`, possibly in
another universe) with Levi coordinates `L`, `L'` for the same based datum `D` and the same
words `w`.

## Declarations

- `toralCoroot E a`: the toral point `χ ↦ ⟨χ, a^∨⟩` of the coroot of `a`, with values in a
  field `E`; `toralCoroot_apply` evaluates it.
- `toLinearMap_smul_coroot`: automorphisms of a root pairing preserve the pairing of a weight
  with the coroot they move.
- `word_corootH`: if the Weyl word `l` carries `α_i` to the root of `a` (in the coordinates
  `L`), then the word image of the simple coroot tangent `H_i` is the toral vector with
  coordinates `toralCoroot E a`. It uses `PinnedWord.word_toral` (which needs the order of the
  Weyl group invertible in `E`) and the compatibility of `L` with the pairing.
- `word_weight`, `words_weight`: a nonzero word vector in the weight space of `χ` has weight
  `χ` equal to the Weyl image of its simple root; so the hypotheses of a chart built from
  words identify the Weyl image of `α_{s(a)}` along `w(a)` with the root of `a`.
- `words_pairing`: if the simple indices of `p` and `p'` are matched through the base of the
  words, the Cartan integers of `p` and `p'` agree (`pairing_transport`).
- `exists_bracket_words`: for a root triple `α_d = α_a + α_c` in `W` there is one integer `N`
  with `⁅X_a, X_c⁆ = N • X_d` and `⁅X'_a, X'_c⁆ = N • X'_d`. By `words_weight` the triple is a
  relation between Weyl images of simple roots, and `exists_bracket_adjoint` applies.
- `exists_bracket_words_opposite`: for opposite roots `α_c = -α_a` there is one integer `N`,
  nonzero in `K` and in `K'`, with `⁅X_a, X_c⁆ = N • H_a` and `⁅X'_a, X'_c⁆ = N • H'_a`, where
  `H_a` is the toral vector with coordinates `toralCoroot K a` (any toral tangent vector with
  these coordinates: a toral tangent vector of a split torus is determined by its
  coordinates). It combines `exists_bracket_opposite_adjoint` with `word_corootH`.

The hypotheses on the fields are that the order of the Weyl group is invertible (for
`word_weight` and `word_corootH`, in both fields for the opposite-root statement) and that
there is `y ≠ 0` with `1 + y ≠ 0` (for the Chevalley models).
