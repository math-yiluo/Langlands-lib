# Factorization of double cosets along ascending words of affine permutations

The module `Langlands.BushnellKutzko.HeckeFactorizationAssembly` proves one theorem,
`Langlands.BushnellKutzko.AffinePerm.exists_factorization`. It is a purely group-theoretic
assembly step: from properties of the images of translations and adjacent exchanges under a
homomorphism `m : affinePerm e →* G`, it produces a factorization of a double coset
`J m(u) J` of exactly the shape required by `PositiveDepthTypeHeckeFactorizationStatement`.

## Mathematical context

In the proof of the Main Theorem (5.6.6) of BK93 (Bushnell–Kutzko, *The admissible dual of
GL(N) via compact open subgroups*, 1993), Lemma (5.6.11) (printed pp. 191–193) shows that for
`w ∈ W̃(𝔅) = ⟨Π⟩ ⋉ W(𝔅)` the image `Ψ[w]` of the standard basis element `[w]` is
invertible and supported on `J w J`. The proof writes a reduced word `w = w' s` and shows
that the convolution `Ψ[w'] * Ψ[s]` is supported on the single double coset `J w J`, by
passing to the auxiliary representation of `U(𝔅) J¹_M` of (5.5.12)–(5.5.13) and using (1.6.1)
and the equality `U(𝔅) w' U(𝔅) s U(𝔅) = U(𝔅) w U(𝔅)` of (5.6.12)–(5.6.13). The theorem here
takes a group-theoretic counterpart, which the source does not state as such, as hypotheses,
in the form "every element of `J m(v) J m(r_i) J` that intertwines lies in `J m(v r_i) J`",
where `r_i = swap e i` is an adjacent exchange in `affinePerm e`. It is
required only for prefixes `v` that ascend at the next letter, which is the form in which
`exists_word` of `Langlands.BushnellKutzko.AffinePermutationWord` produces words.

## Statement

`exists_factorization`: let `G` be a group, `J` a subgroup, `I` and `B` subsets of `G`,
`0 < e` and `m : affinePerm e →* G`. Write `Π_a = m (shift e a)` for `a : ℤ` and, for
`i : Fin e`, `r_i = swap e i` for the adjacent exchange in `affinePerm e` and `s_i = m(r_i)` for
its image in `G`. Suppose

- (`hshift`) for every `a : ℤ`: `Π_a ∈ B`, `Π_a` normalizes `J` (the image of `J` under
  conjugation by `Π_a` is `J`), and `Π_a ∈ I`;
- (`hswap`) if `2 ≤ e`, then for every `i`: `s_i ∈ B`, `s_i ∈ I`, and every element of
  `J s_i J s_i J` lying in `I` lies in `J` or in `J s_i J`;
- (`hstep`) if `2 ≤ e`, then for every `v ∈ affinePerm e` and every `i` with
  `v i < v (i + 1)`: every element of `J m(v) J s_i J` lying in `I` lies in
  `J m(v r_i) J` (the product `v r_i` is taken in `affinePerm e`).

Then for every `u ∈ affinePerm e` and every `y ∈ J m(u) J` there are `p ∈ G` and a list
`l = [t₁, …, t_k]` of elements of `G` (in the proof each `t_j` is one of the `s_i`) such that

- `p ∈ B`, `p` normalizes `J` and `p ∈ I`;
- every `t ∈ l` lies in `B`, satisfies `t * t = 1`, lies in `I`, and every element of
  `J t J t J` lying in `I` lies in `J` or in `J t J`;
- `y ∈ J (p t₁ ⋯ t_k) J`;
- for `j < k`, every element of `J (p t₁ ⋯ t_j) J t_{j+1} J` lying in `I` lies in
  `J (p t₁ ⋯ t_{j+1}) J`.

In the application `I` is the set of elements intertwining the type and `B` is the set of
elements with image in `B_β^×`.

## Proof

`AffinePerm.exists_word` writes
`u = word e a l = shift e a * swap e l₀ * ⋯ * swap e l_{k-1}` for a list `l = [l₀, …, l_{k-1}]`
in `Fin e`, with every prefix ascending at the next letter, and with `l = []` unless `2 ≤ e`.
Take `p = Π_a` and `[t₁, …, t_k] = [s_{l₀}, …, s_{l_{k-1}}]`. Since `m` is a homomorphism,
`m (word e a l') = p * (l'.map (i ↦ s_i)).prod` for every list `l'` in `Fin e`, so
`y ∈ J p t₁ ⋯ t_k J` is the
hypothesis `y ∈ J m(u) J`. The involution property is `swap_mul_self` mapped by `m`. The
step condition for `j` is `hstep` applied to the prefix `v = word e a (l.take j)`, using
`word_take_succ` to identify `v * swap e l_j` with `word e a (l.take (j + 1))`. The case
`e < 2` needs no swap hypotheses, since then the list is empty.
