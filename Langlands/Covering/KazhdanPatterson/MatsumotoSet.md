# Matsumoto's set and its two commuting actions

The module `Langlands.Covering.KazhdanPatterson.MatsumotoSet` defines `MSet c m`, the set of
pairs `(s, w)` of an invertible matrix `s ∈ GL_{m+1}(F)` and a point `w` of the Weyl set such that
`s ∈ U · phi w · U` for the upper unipotent group `U`. This is the set `X` of J. Milnor,
*Introduction to Algebraic K-Theory* (1971), §12, printed p. 116 (PDF p. 120), defined by the
condition `ρ(s) = φ(w)` and taken here over `GL_{m+1}` instead of `SL_n`.

On `MSet c m` act, on the left,

* `lam k : (s, w) ↦ (diag(k) s, lmul k w)` for `k ∈ TorusExt c (m + 1)`,
* `mu t : (s, w) ↦ (t s, w)` for `t ∈ U`,
* `eta i : (s, w) ↦ (N_i s, Lop i w u)`, `u` the superdiagonal entry at `i` of the left factor of a
  decomposition (independent of the choice where it matters, by `adj_left_unique`),

and, on the right, `lamS k`, `muS t`, `etaS j` (compare Milnor's `λ*`, `μ*`, `η*_β`, printed
pp. 116–118, PDF pp. 120–122). `eta_decomp`, `etaS_decomp` and the analogous lemmas give
decompositions of the images.

The reflection `N_i` is the same signed matrix on both sides: in Milnor's notation it is
`m_α(-1) = m_α(1)⁻¹` (see `MatsumotoWeylSet`). Milnor's `η_α` multiplies by `m_α(1)` on the left
and his `η*_β` by `m_β(-1)` on the right, so `eta` and `etaS` are the analogues of his
operations for this choice of representative, not the same permutations.

Main results:

* `eta_etaS`: `eta i (etaS j x) = etaS j (eta i x)`. This is the form of **Milnor's
  Lemma 12.10** for the reflection generators with the representative `N_i` on both sides. It
  follows from `left_decomp`, `right_decomp`, additivity of superdiagonal entries and the
  identity `Lop_Rop` of the Weyl set;
* the remaining commutations of a left with a right generator (`eta_lamS`, `eta_muS`, `lam_etaS`,
  `mu_etaS`, `lam_lamS`, `lam_muS`, `mu_lamS`, `mu_muS`);
* `eta_eta`: `eta i ∘ eta i = lam (htil c i)`, and `etaS_etaS`, using `Lop_Lop`, `Rop_Rop` and
  `nmat_mul_self`, `N_i² = diag(ε_i)`;
* the multiplicativity of `lam`, `lamS`, `mu`, `muS`.

Source: J. Milnor, *Introduction to Algebraic K-Theory* (1971), §12, printed pp. 116–120
(PDF pp. 120–124), source ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
