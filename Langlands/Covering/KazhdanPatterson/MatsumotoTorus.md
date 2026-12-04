# Matsumoto's extension of the diagonal torus

The module `Langlands.Covering.KazhdanPatterson.MatsumotoTorus` (namespace
`Langlands.KazhdanPatterson.Matsumoto`) constructs, from a Steinberg symbol `c` on a field `F`
with values in a commutative group `A`, a central extension of the diagonal torus of `GL_n(F)`
by `A`, together with automorphisms of it attached to the signed permutation matrices `N_σ`.
These automorphisms do not form an action of the permutation group; their composition law is
`torusAct_simpleSwap_comp` below.

* `sy c a b` is `c a b` in the additive group `Additive A`; the module records its laws
  (bimultiplicativity, `sy_neg_self`, skew symmetry `sy_swap`, `sy_steinberg`,
  `c(a, a) = c(-1, a)`, `2 c(-1, x) = 0`).
* `beta c d e = ∑_{l < k} c(d_k, e_l)` is biadditive; `TorusExt c n` is the set of pairs
  `(d, a)` of `d : Fin n → Fˣ` and `a`, with the product
  `(d, a)(e, b) = (d e, a + b + β(d, e))`. This is a variant of the group `H` of J. Milnor,
  *Introduction to Algebraic K-Theory* (1971), §12, printed p. 109 (PDF p. 113), over the
  whole diagonal torus: Milnor's product uses `∏_{i ≥ j} c(u_i, v_j)`, with the weak
  inequality, where `β` sums over the strict inequality. `ofA` embeds `A` centrally
  (`ofA_mem_center`), and `commutatorElement_eq` computes the commutator
  `(d, a)(e, b)(d, a)⁻¹(e, b)⁻¹` as `ofA (kappa c d e)` with `kappa c d e = β(d, e) - β(e, d)`.
* `kappa_eq_neg_sum`: if `∏_i e_i = 1`, then `kappa c d e = -∑_i c(d_i, e_i)`. By skew symmetry
  `kappa c d e` is the sum of `c(d_k, e_l)` over all `k ≠ l`, and the sum over all pairs is
  `∑_k c(d_k, ∏_l e_l) = 0`. Milnor's Lemma 12.1 gives, for his cocycle and the same commutator
  order, the product `∏_i c(u_i, v_i)` on determinant-one diagonals. So the commutator pairing
  of `TorusExt` is the inverse of Milnor's.
* `torusAct c σ` is the automorphism of `TorusExt c n` lifting conjugation by the signed
  permutation matrix `N_σ`: it permutes the diagonal entries by `σ` and adds to the `A`-coordinate
  the inversion term `gamma0 c σ e = ∑_{k < l, σ l < σ k} c(e_k, e_l)` and the sign term
  `signSum c σ e = ∑_k c(colSign σ k, e_k)` (compare Milnor's Lemma 12.3, printed p. 111,
  PDF p. 115). The homomorphism property rests on `beta_perm`.
* `torusAct_simpleSwap_comp` is the composition law with a simple reflection:
  `θ_{s_i} ∘ θ_σ = θ_{s_i σ}`, followed by conjugation by `htil c i` when `σ⁻¹` inverts the
  simple root `i`. Here `htil c i = (ε_i, c(-1, -1))` lifts the sign matrix `ε_i = N_{s_i}²`
  with `-1` in positions `i, i + 1`, and `kappa_eps` computes conjugation by it. This
  correction can be nontrivial: for instance `θ_{s_i} ∘ θ_{s_i}` is conjugation by `htil c i`
  (`θ_1` is the identity, `torusAct_one`), which multiplies an element `(d, a)` by the central
  element `c(-1, d_i) c(-1, d_{i+1})` (`htil_conj`); this need not be the identity, even on
  determinant-one diagonals. This matches Milnor, whose automorphisms are attached to monomial
  matrices and compose through the products of those matrices, signs included.
* `dpair i t` is the diagonal vector with `t`, `t⁻¹` in positions `i`, `i + 1`; `beta_dpair_left`,
  `beta_dpair_right`, `gamma0_pair` and `signSum_pair` evaluate the cocycle and the automorphisms on
  vectors supported on an adjacent pair.

Source: J. Milnor, *Introduction to Algebraic K-Theory* (1971), §12, Lemmas 12.1–12.3, printed
pp. 109–111 (PDF pp. 113–115), source ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`. Milnor works inside
`SL_n(F)` and attaches an automorphism `α(m)` of his group `H` to each monomial matrix `m`
(Lemma 12.3), through which his group `W₀` acts on `H`; here the automorphisms are given by an
explicit formula on all of the diagonal torus of `GL_n(F)`, attached to the signed permutation
matrices `N_σ`, and their laws are proved directly. The strict-index
cocycle differs from Milnor's by the bimultiplicative term `∑_i c(u_i, v_i)`; on
determinant-one diagonals this changes the commutator pairing to its inverse
(`kappa_eq_neg_sum`), and the final identification of the kernel accounts for that inversion.
