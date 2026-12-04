# Bruhat decompositions under the generators

The module `Langlands.Covering.KazhdanPatterson.MatsumotoDecomp` treats decompositions
`IsDecomp s w t t'`, meaning `s = t · phi w · t'` with `t, t'` upper unipotent. `adj t i` is the
superdiagonal entry of `t` at the simple root `i`; it is additive (`adj_mul`).

* `adj_left_unique`, `adj_right_unique`: when `σ⁻¹` inverts the simple root `i`, the entry
  `adj t i` is the same for all decompositions of `s` over `w`. Likewise `adj t' j` when `σ`
  inverts `j`. The proof compares `t₂⁻¹ t₁ = phi w (t₂' t₁'⁻¹) (phi w)⁻¹` entrywise.
* `phi_mul_transvectionUnit`: moving a transvection across `phi w`.
* `left_decomp`: from a decomposition of `s`, a decomposition of `N_i s` over
  `Lop i w (adj t i)`. Its left factor has entry `rhoL i w (adj t i)` at `i`. Its right factor is
  `q t'`, where `q` has entries `deltaL i j w (adj t i)` at every simple root `j`.
* `right_decomp`: likewise, a decomposition of `s N_j` over `Rop j w (adj t' j)`, with left factor
  `t q` and entries given by `deltaR` and `rhoR`.
* `diag_left_decomp`, `diag_right_decomp`: decompositions of `diag(k) s` over `lmul k w` and of
  `s diag(k)` over `rmul k w`.

The case distinctions in `left_decomp` and `right_decomp` are those of the proof of Lemma 12.7 of
J. Milnor, *Introduction to Algebraic K-Theory* (1971), printed pp. 114–116 (PDF pp. 118–120),
including the explicit equations (2)–(5) recorded there, source ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
