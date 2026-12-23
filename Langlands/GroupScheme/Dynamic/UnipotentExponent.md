# The exponent of the points of dynamic unipotent subgroups in characteristic `p`

The module `Langlands.GroupScheme.Dynamic.UnipotentExponent` proves that, over a field `K` of
characteristic `p`, the points of the unipotent subgroups `U(χ)` of an affine group scheme of
finite type have exponent a power of `p` that is uniform in the cocharacter `χ`.

## Matrices

Fix weights `e : n → ℤ` and a commutative ring `A`.

- `weightRank e i` is the number of distinct values of `e` that are at most `e i`. It lies between
  `1` and `Fintype.card n` (`one_le_weightRank`, `weightRank_le_card`) and is strictly monotone
  in `e i` (`weightRank_lt_weightRank`).
- `weightRank_add_le_of_pow_apply_ne_zero`: if `M i j = 0` whenever `e i ≤ e j`, then a nonzero
  entry `(M ^ k) i j` forces `weightRank e j + k ≤ weightRank e i`. The proof is by induction on
  `k`, expanding `M ^ (k + 1) = M ^ k * M`: a nonzero term `(M ^ k) i l * M l j` needs
  `e j < e l`.
- `pow_card_eq_zero_of_apply_eq_zero`: such an `M` satisfies `M ^ Fintype.card n = 0`.
- `pow_eq_one_of_mem_blockUnipotentSubgroup`: if `A` has prime characteristic `p` and
  `Fintype.card n ≤ p ^ E`, every `g` in `blockUnipotentSubgroup A e` satisfies `g ^ (p ^ E) = 1`.
  Write `g = 1 + (g - 1)`. Then `(1 + (g - 1)) ^ (p ^ E) = 1 + (g - 1) ^ (p ^ E)` by
  `add_pow_char_pow_of_commute`, and the last term vanishes by the previous item. For empty `n`
  the matrix ring is trivial.

## Group schemes

- `GeneralLinear.pow_eq_one_of_mem_unipotent_carrier`: for a cocharacter `ψ` of `GL_n` over `K`
  of characteristic `p` and `Fintype.card n ≤ p ^ E`, every point of `U(ψ)` over a test scheme
  `U` has exponent dividing `p ^ E`. As in `GeneralLinear.isSolvable_unipotent_carrier`, a
  constant matrix conjugates `ψ` to a diagonal cocharacter of weights `e`
  (`exists_matrix_innerIso_comp_eq_diagonalCocharacter`), and the conjugated point lies in
  `blockUnipotentSubgroup Γ(U, ⊤) e`. If `Γ(U, ⊤)` is nonzero, it has characteristic `p`,
  because the ring map from `K` is injective (`charP_of_injective_ringHom`). Otherwise `GL_n`
  over it is trivial.
- `Dynamic.exists_pow_eq_one_of_mem_unipotent`: for an affine group scheme `G` locally of finite
  type over `K` of characteristic `p`, there is `E` such that for every cocharacter `χ` of `G`,
  every test scheme `U` and every point `x` of `U(χ)` over `U`, `x ^ (p ^ E) = 1`. The proof
  embeds `G` as a closed subgroup of some `GL_N` (`affineLinearEmbeddingStatement`), and takes
  `E = N`, so that `N < p ^ N`. Composition with the embedding is an injective homomorphism on
  points, and it maps `U(χ)` into `U(χ ≫ ρ)` (`unipotent_le_comap`).
