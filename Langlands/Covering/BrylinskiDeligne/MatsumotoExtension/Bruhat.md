# The Bruhat decomposition `G = U N U` and its moves

The module `Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Bruhat` proves the Bruhat
decomposition with uniqueness of the middle factor for the Chevalley group `D.chevSub K` of
integral Chevalley data over a field. This is Steinberg, *Lectures on Chevalley Groups*,
Theorem 4′ (printed p. 26, PDF p. 39), in the coarse form `G = ⊔_n U n U` over the elements
`n` of `N = D.weylSub K`. The module also records how the middle factor changes under left or
right multiplication by a simple Weyl matrix. Matsumoto's construction (*Sur les sous-groupes
arithmétiques*, §6, printed p. 40, and §7, printed pp. 44–46) uses these moves to define its
left and right operators.

## Existence and uniqueness

`exists_bruhat` writes every element of the Chevalley group as `u n u'` with `u, u' ∈ U⁺` and
`n ∈ N`. It starts from the Bruhat decomposition `G = B N B` of `MatrixWeyl` and absorbs the
torus factors of `B = T U⁺` into `n`.

`bruhat_unique` proves that `n` is unique.

1. The disjointness of the Bruhat cells (`inv_mul_mem_torusSub_of_cells`) shows that two
   middle factors differ by a torus element `t`: `m = n t`.
2. Then `n⁻¹ (v⁻¹ u) n = t (v' u'⁻¹)` is a unitriangular matrix conjugated by `n`. It is equal
   to a torus element times a unitriangular matrix.
3. Such a matrix has the characteristic polynomial `(X - 1)^n` of a unitriangular matrix. The
   characteristic polynomial of a torus element times a unitriangular matrix is that of the
   torus element, by `charpoly_eq_of_blocks` for block-triangular matrices.
4. Comparing them (`torusHom_eq_one_of_conj`, using the triangular structure `utSub_diag`,
   `utSub_offdiag` of `U⁺` in the weight order) forces `t = 1`.

`bruhatN D K g` is this middle factor (and `1` outside the Chevalley group). `bruhatN_spec`
gives the decomposition, and `bruhatN_eq` characterizes `bruhatN` by any such decomposition.

The middle factor has the following equivariance properties:

- `bruhatN_pos_mul` and `bruhatN_mul_pos`: it is unchanged by multiplication by `U⁺` on
  either side;
- `bruhatN_torus_mul` and `bruhatN_mul_torus`: it is multiplied by torus elements;
- `bruhatN_inv`: it is inverted by inversion;
- `bruhatN_of_mem_weylSub`: it is the element itself on `N`.

## Rank-one formulas

`wn_mul_x` and `x_mul_wn` are the rank-one identities in the image of `SL₂`, for units `a`
and `c` of `K`:

- `n_α x_α(a) = x_α(-a⁻¹) h_α(-a⁻¹) x_{-α}(a⁻¹)`;
- `x_α(c) n_α = x_{-α}(c⁻¹) h_α(-c) x_α(-c⁻¹)`.

`inv_conj_x_mem_posSub` and `conj_x_mem_posSub` are the root criterion of `WeylPart` in the
form used here. `weylPerm_opp` says that Weyl permutations commute with `j ↦ -j`.

## Moves

Let `n ∈ N` have Weyl element `w`, let `v ∈ U⁺`, and let `α`, `β` be simple roots.

- **Left move, Weyl case** (`bruhatN_wn_mul_of_weyl`): for `a ∈ K` with `a = 0` or
  `w⁻¹(α) > 0`, the middle factor of `n_α x_α(a) n v` is `n_α n`. The parameter `a` may be
  zero.
- **Left move, torus case** (`bruhatN_wn_mul_of_torus`): for a unit `a` of `K` with
  `w⁻¹(α) < 0`, the middle factor of `n_α x_α(a) n v` is `h_α(-a⁻¹) n`, by `wn_mul_x`.
- **Right move, Weyl case** (`bruhatN_mul_wn_of_weyl`): for `c ∈ K` with `c = 0` or
  `w(β) > 0`, the middle factor of `v n x_β(c) n_β` is `n n_β`. The parameter `c` may be
  zero.
- **Right move, torus case** (`bruhatN_mul_wn_of_torus`): for a unit `c` of `K` with
  `w(β) < 0`, the middle factor of `v n x_β(c) n_β` is `n h_β(-c)`, by `x_mul_wn`.
- `bruhatN_wn_mul_posMinus` and `bruhatN_mul_posMinus_wn` absorb a factor from the group
  `U'_α` of the positive roots other than `α`, which `n_α` normalizes into `U⁺`
  (`wn_inv_conj_mem_posMinusSub`). Every element of `U⁺` is `u' x_α(a)` with `u' ∈ U'_α`
  and `a ∈ K` (the Library's `ChevalleyData.exists_posMinus_mul_x`), so the moves apply to
  every point.

The dichotomies `bruhatN_wn_mul_cases` and `bruhatN_mul_wn_cases` summarize the moves. The
middle factor of `n_α g` is either `n_α · bruhatN g` or `h_α(s) · bruhatN g` for some unit
`s`. The middle factor of `g n_β` is either `bruhatN g · n_β` or `bruhatN g · h_β(s)`.
