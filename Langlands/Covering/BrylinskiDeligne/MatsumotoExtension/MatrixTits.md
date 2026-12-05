# Tits's lemma for the section of the Weyl group

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.MatrixTits` proves the
root-group part of Matsumoto's Lemma 7.2(b) (*Sur les sous-groupes arithmétiques des groupes
semi-simples déployés*, printed p. 45, PDF p. 46). Let `D` be integral Chevalley data over a
field `K` whose simple coroots span the cocharacter lattice, and let `n(σ) = nsec D K σ` be
Tits's section. If a Weyl element `σ` sends the simple root `β` to the simple root `α`, then
conjugation by `n(σ)` sends `x_β(v)` to `x_α(v)` and `x_{-β}(v)` to `x_{-α}(v)`
(`nsec_conj_of_eq`). If `σ` sends `β` to `-α`, it sends `x_β(v)` to `x_{-α}(-v)` and
`x_{-β}(v)` to `x_α(-v)` (`nsec_conj_of_eq_opp`).

## Injectivity in rank one

- `corootChar_injective`: the coroot character `u ↦ h_a(u)` of a simple root is injective
  when the coroots span the cocharacter lattice. Evaluate at the fundamental weight of `a`.
  `corootChar_eq_one_self` is the special case needed below.
- `φ_injective`: the homomorphism `D.φ a K : SL₂(K) → GL_n(K)` of a simple root is injective.
  A matrix in its kernel either is upper triangular, and then the factorization `T ⋉ U⁺`
  (`torusHom_mul_eq_iff`) and the injectivity of the coroot character force it to be `1`, or
  it lies in the big cell. In the second case its image lies in `B n_a B`, which does not meet
  `B` by `wn_not_mem_borelSub` and the disjointness of the cells.
- Auxiliary facts: `coe_sl2_upper_lower_upper` computes the product
  `upper(c) lower(-c') upper(c)` in `SL₂`. The lemmas `opp_ne_self`, `opp_opp`,
  `wsimple_mul_self` and `wsimple_conj` record that `j ↦ -j` is a fixed-point-free involution,
  that `s_i² = 1`, and that `σ s_β σ⁻¹ = s_{σβ}`. `wn_mul_x_self` and `wn_mul_x_opp` conjugate
  `x_{±i}` by `n_i`.

## The lemma

Assume `σβ = α`. Then `σ s_β = s_α σ` in the Weyl group. The lengths add on both sides,
because `σβ > 0` and `σ⁻¹α > 0`. The braid relations of the `n_i` therefore give
`n(σ) n_β = n(σ s_β) = n(s_α σ) = n_α n(σ)` (`nsec_mul_simple`, `nsec_simple_mul`).

By `weylSub_conj_x`, conjugation by `n(σ)` sends `x_β(v)` to `x_α(c v)` and `x_{-β}(v)` to
`x_{-α}(c' v)` for some scalars `c` and `c'`. Conjugating `n_β = x_β(1) x_{-β}(-1) x_β(1)` by
`n(σ)` gives `n_α`:

`x_α(c) x_{-α}(-c') x_α(c) = x_α(1) x_{-α}(-1) x_α(1)`.

Both sides are images under `D.φ α K`, so by `φ_injective` the corresponding matrices in
`SL₂(K)` agree. Their `(1,0)` entries give `c' = 1`, and then the `(0,0)` entries give
`c = 1`.

The case `σβ = -α` reduces to the first one with `τ = σ s_β`, which sends `β` to `α`.
