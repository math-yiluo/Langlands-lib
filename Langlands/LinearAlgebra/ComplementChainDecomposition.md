# Decomposition along an increasing chain with complements

This is lattice-theoretic infrastructure for the slope decomposition of a representation on
which a decreasing chain of subgroups acts through a finite group.

Let `α` be a complete modular lattice and `a, b : ℕ → α`, with `a` monotone, `b` antitone,
`b 0 = ⊤`, and `a n` a complement of `b (n + 1)` for every `n`. The module proves:

- `sup_inf_succ_eq`: `a n ⊔ (a (n + 1) ⊓ b (n + 1)) = a (n + 1)`, by the modular law and
  `a n ⊔ b (n + 1) = ⊤`.
- `le_iSup_inf`: every `a n` lies below `⨆ m, a m ⊓ b m`, by induction on `n` from
  `a 0 = a 0 ⊓ b 0`. `iSup_inf_eq_top` gives `⨆ m, a m ⊓ b m = ⊤` if some `a N = ⊤`.
- `inf_eq_bot_of_lt`: if `a N = ⊤`, then `b (N + 1) = ⊥`, so `a n ⊓ b n = ⊥` for `n > N`.
  This lemma needs no modularity.
- `iSupIndep_inf`: the elements `a n ⊓ b n` are supremum-independent: for every `n`, the
  element `a n ⊓ b n` is disjoint from the supremum `s` of the elements of other index.
  - For `n = 0`, every other index `j` has `j ≥ 1`, so `a j ⊓ b j ≤ b j ≤ b 1` and
    `s ≤ b 1`. Since `a 0 ⊓ b 0 ≤ a 0` and `a 0` is a complement of `b 1`, the meet is `⊥`.
  - For `n = m + 1`, an index `j ≤ m` gives `a j ⊓ b j ≤ a j ≤ a m`, and an index
    `j ≥ m + 2` gives `a j ⊓ b j ≤ b j ≤ b (m + 2)`. So `s ≤ b (m + 2) ⊔ a m`. By the
    modular law and `a m ⊓ b (m + 1) = ⊥`, `(b (m + 2) ⊔ a m) ⊓ b (m + 1) = b (m + 2)`.
    Hence `(a (m + 1) ⊓ b (m + 1)) ⊓ (b (m + 2) ⊔ a m) = a (m + 1) ⊓ b (m + 2) = ⊥`, as
    `a (m + 1)` is a complement of `b (m + 2)`.

The section `Reindex` moves such a family along a map `g : ℕ → ι`, for a family `M : ι → α`
with `M (g n) = u n` that is `⊥` off the range of `g`. Then `M` is independent if `u` is
(`iSupIndep_of_comp`), and `⨆ M = ⨆ u` (`iSup_eq_of_comp`). The support of `M` lies in the
image of the support of `u` (`support_subset_image`). No injectivity of `g` is assumed: a
value `M (g n)` of a non-injective `g` is shared by several `n`, and independence of `u`
forces it to be `⊥` there.

`isInternal_of_chain` combines these results for submodules of a module `V`. Suppose
`M (g n) = a n ⊓ b n`, `M` is `⊥` off the range of `g`, and `a N = ⊤`. Then `M` is an
internal direct sum decomposition of `V` (`DirectSum.IsInternal M`), and only finitely many
of its members are nonzero.

For a decreasing chain of subgroups `Y 1 ≥ Y 2 ≥ ⋯` acting on `V`, take `a n = V^{Y (n+1)}`,
and `b n = I(Y n)` for `n ≥ 1` (the span of the `g v - v`, `g ∈ Y n`), with `b 0 = ⊤`. Here
`a n ⊓ b n` is the part of `V` fixed by `Y (n + 1)` and spanned by the `g v - v` with
`g ∈ Y n`. The complement hypothesis is the splitting `V = V^{Y m} ⊕ I(Y m)` for `m ≥ 1`. In
characteristic zero it holds when each `Y m` acts through a finite group of operators
(`Langlands.FiniteImageSplitting.isCompl_fixedVectors_coinvariantsKer`).
