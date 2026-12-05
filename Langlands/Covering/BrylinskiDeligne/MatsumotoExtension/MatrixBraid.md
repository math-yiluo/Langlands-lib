# Braid relations of the simple Weyl matrices

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.MatrixBraid` proves
Steinberg's Lemma 56(a) (*Lectures on Chevalley Groups*, AMS 2016, printed p. 87, PDF
p. 100) for the matrices `n_i = D.wn i` of integral Chevalley data `D` over a field `K`,
assuming that the simple coroots span the cocharacter lattice. For simple roots `a` and `c`,
let `m = braidLen b a c` be the order of `s_a s_c`. Then the two alternating products of `n_a`
and `n_c` with `m` factors agree (`nword_alternatingWord_braidLen`).
`satisfiesBraidRelations_wn` repackages this as `Langlands.Group.SatisfiesBraidRelations`
for the family `i ↦ D.wn i`.

## Rank-one subgroups

The proof works in the images of the homomorphisms `D.φ a K : SL₂(K) → GL_n(K)` of the simple
roots.

- `sl2_eq_diag_mul_upper` and `sl2_eq_bruhat` are the two Bruhat cells of `SL₂(K)`.
  `sl2Diag_eq_unipotent` writes a diagonal matrix as a product of six unipotent matrices.
- `φ_eq_of_lower_eq_zero` and `φ_mem_bigCell` transport these cells: the image of an
  upper triangular matrix is `h_a(t) x_a(s)`, and the image of any other matrix lies in
  `B n_a B`.
- `wn_not_mem_borelSub` and `wn_not_mem_torusSub` say that `n_a` lies neither in `B` nor in
  the torus (from the Tits system).
- `φ_eq_of_mem_borelSub` says that an element of the rank-one subgroup that lies in `B` is
  `h_a(t) x_a(s)`.
- `wn_inv_mul_wn_not_mem_torusSub` says that for distinct simple roots `n_a⁻¹ n_c` is not
  in the torus. Conjugation by `n_a⁻¹ n_c` carries `x_a(1)` to `x_{s_a s_c(a)}(±1)`
  (`wn_conj_x` for `n_c`, then `wn_inv_conj_x` for `n_a⁻¹`), while a torus element carries it
  to `x_a(t)` for some `t` (`torusHom_conj_x`). If `n_a⁻¹ n_c` were toral, then
  `root_eq_of_x_eq` would give `s_a s_c(a) = a`, hence `s_c(a) = s_a(a) = -a`, that is,
  `2 α_a - ⟨α_a, α_c^∨⟩ α_c = 0`. This contradicts the linear independence of the simple
  roots `a` and `c`.
- `eq_one_of_mem_range_φ` says that the rank-one subgroups of two distinct simple roots meet
  trivially. A common element lies in `B` by the disjointness of the Bruhat cells, so it is
  `h_a(t) x_a(s) = h_c(t') x_c(s')`. The uniqueness of the factorization `T ⋉ U⁺`
  (`torusHom_mul_eq_iff`) and the independence of the root matrices (`root_eq_of_x_eq`)
  give `x_a(s) = x_c(s') = 1` and `h_a(t) = h_c(t')`. Since the coroots span the
  cocharacter lattice, `corootChar_eq_one` forces `t = t' = 1`.

## The braid relation

`nword_conj_φ_mem` says that conjugation by the matrix word of a Weyl word `w` with
`w(y) = ±β` carries the rank-one subgroup of `y` into that of `β`. It checks this on the
generators `x_{±y}(s)` of `SL₂`, using `nword_conj_x` from
`Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.MatrixWeyl`.

Let `X` and `Y` be the matrix products of the two alternating words of length `m`, the one
ending in `c` and the one ending in `a`. Peeling off the last letter or the first letter gives
the decompositions `u·c = f_x·v` of the word of `X` and `v·a = f_y·u` of the word of `Y`. Here
`u` and `v` are alternating words of length `m - 1` (ending in `a` and in `c` respectively),
`f_x` is the first letter of the word of `X`, and `f_y` is the first letter of the word of
`Y`. The braid relation in the Weyl group (`wordPerm_alternatingWord_braidLen`) says that the
two words have the same Weyl permutation, so `w_u s_c = s_{f_y} w_u` and
`s_{f_x} w_v = w_v s_a`. Hence `w_u s_c w_u⁻¹ = s_{f_y}` and `w_v s_a w_v⁻¹ = s_{f_x}`, which
give `w_u(c) = ±f_y` and `w_v(a) = ±f_x` (`eq_or_eq_neg_of_reflectionPerm_eq`). Using
`X = n(u) n_c = n_{f_x} n(v)` and `Y = n_{f_y} n(u) = n(v) n_a`, the product `X Y⁻¹` lies in
both rank-one subgroups:

- `X Y⁻¹ = (n(u) n_c n(u)⁻¹) n_{f_y}⁻¹` lies in the subgroup of `f_y`, because conjugation by
  `n(u)` carries the subgroup of `c` into that of `f_y` (`nword_conj_φ_mem`);
- `X Y⁻¹ = n_{f_x} (n(v) n_a⁻¹ n(v)⁻¹)` lies in the subgroup of `f_x`, because conjugation by
  `n(v)` carries the subgroup of `a` into that of `f_x`.

For example, for `m = 3` the words are `c·a·c` and `a·c·a`, so `f_x = c`, `f_y = a`, the first
expression ends in `n_a⁻¹` and the second starts with `n_c`.

The letters `f_x` and `f_y` are the two simple roots `a` and `c` in some order (`f_x = c` and
`f_y = a` when `m - 1` is even, and the reverse when it is odd). These roots are distinct, so
`eq_one_of_mem_range_φ` gives `X Y⁻¹ = 1`. This is Steinberg's argument for Lemma 56(a).
