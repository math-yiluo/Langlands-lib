# Block determinant heights for the standard parabolic family of `GL_n`

Module `Langlands.Global.GeneralLinearStandardFamilyBlockHeights` computes the logarithmic
heights of the standard parabolics of `GL_n` over a number field `F` in block coordinates. It
imports the module `Langlands.Global.GeneralLinearStandardFamilyBlockCharacters`, which defines
the identifications `parabolicIso`, `leviIso` with the matrix subgroups and the block characters
`blockCharacter F B j`, evaluates their logarithms (`characterLog_blockCharacter`,
`characterLog_map_blockCharacter`) and computes the Iwasawa height through them
(`height_blockCharacter`) for fields in any universe; this module works with `F : Type`. For a
block shape `B = (n₁, …, n_m)` of `n`, the standard parabolic
`P = (family F n).P (blockIndex F n B)` of the standard parabolic family `family F n` (module
`Langlands.Global.GeneralLinearStandardParabolicFamily`) carries the rational characters
`χ_j(p) = det(p_j)`, the determinants of the diagonal blocks. The logarithmic functional of `P`
at `χ_j` is `log |det p_j|_𝔸`, so the Iwasawa height `H_P(g)` has the coordinates
`log |det q_j|_𝔸` for any factorization `g = q k` with `q ∈ P(𝔸)` and `k` in the standard
maximal compact subgroup. This module shows that a point of the Levi whose blocks have
determinant of norm one has trivial logarithmic functional, and it identifies centred combinations of the `χ_j` that
lie in the relative parameter space of `P`, and shows that they detect the logarithmic functional
of the points of the relative positive split subgroup.

## Setting and notation

`J = blockIndex F n B` is the standard index of the block shape, `P`, `M`, `p : P ⟶ GL_n` and
`l : M ⟶ P` are the standard parabolic, its standard Levi and their inclusions in the family.
`PB = blockParabolicScheme (Fin n) 𝕜 wt` and `MB = blockLeviScheme (Fin n) 𝕜 wt` are the block
parabolic and block Levi group schemes of `GL_n` defined by matrix conditions, with
`wt = blockShapeWeight B`, the inclusion `pB : PB ⟶ GL_n` and `lB = blockLeviInclusion F B`.
For a group scheme `H` over `F`, `characterLog F H x` is the additive map
`χ ↦ log ‖χ(x)‖` on rational characters, where `‖·‖` is the idelic norm. `|det m|_𝔸` is written
`determinantNorm F k m` for `m ∈ GL_k(𝔸)`, and `blockDeterminantNorm F B j q` is this norm of the
`j`-th block of a block Levi point `q`. `leviPointsHom B m` is the tuple of blocks of a point `m`
of the standard Levi, and `matrixLeviPoint F B m` the tuple of blocks of a point of `MB`.

## Main declarations

**Identification with the matrix subgroups.**

- `matrixLeviPoint_leviIso`: for `m ∈ M(𝔸)`, the blocks of the image of `m` in `MB(𝔸)` are
  `leviPointsHom B m`.

**Levi points with block determinants of norm one.**

- `characterLog_blockLevi_eq_zero`: a point of `MB(𝔸)` all of whose blocks have
  `|det|_𝔸 = 1` has `characterLog F MB m = 0`.
- `characterLog_eq_zero_of_determinantNorm`: a point `m ∈ M(𝔸)` with `|det m_i|_𝔸 = 1` for all
  `i` has `characterLog F M m = 0`.

**Relative parameters.**

- `relativeBlockParameter F B j` (a definition): the real parameter
  `χ_j − (n_j / n) ∑_i χ_i` in `X^*(P) ⊗ ℝ`, written `1 ⊗ χ_j − (n_j / n) • ∑_i 1 ⊗ χ_i`.
- `realParameterPairing_relativeBlockParameter`: for every functional `H` on `X^*(P)`, the
  pairing of `relativeBlockParameter F B j` with `H` is
  `H(χ_j) − (n_j / n) ∑_i H(χ_i)`.
- `relativeBlockParameter_mem`: `relativeBlockParameter F B j ∈ relativeParameterSpace p`, that
  is, it pairs to zero with `characterLog F P x` for every `x ∈ P(𝔸)` whose image in `GL_n(𝔸)`
  lies in the canonical split centre `A_G`.
- `characterLog_relativeParabolicSplitPoint_eq_zero`: let `b` be a point of the relative positive
  subgroup `relativePositiveSubgroup (l ≫ p) ((family F n).a J)`, the points of the positive split
  component `A_M` of `M` that have norm one in `GL_n`, and let `relP b` be its image
  `(family F n).relativeParabolicSplitPoint J b` in `P(𝔸)`. If
  `⟨relativeBlockParameter F B j, characterLog F P (relP b)⟩ = 0` for all `j`, then
  `characterLog F P (relP b) = 0`.

## Proofs

**Isomorphisms.** `matrixLeviPoint_leviIso` follows from the injectivity of the block diagonal
embedding `B.leviEmbedding` and `leviIso_hom_comp`.

**Levi points.** `characterLog` of a restricted character is `characterLog` of the image point
(`characterLog_map`). For `PB`, the logarithm at `parabolicBlockCharacter B 𝕜 j` is
`log |det q_j|_𝔸` (`characterLog_parabolicBlockCharacter`). The block determinant characters
of `MB` form a basis of its character group (`blockDeterminantBasis`). If a point of `MB(𝔸)` has
all block determinant norms one, the normalized logarithmic functional `characterLog` vanishes on
this basis, hence (by additivity) on the whole character lattice; equivalently, every rational
character takes a value of idelic norm one at that point. The character values themselves need
not be one: over `ℚ` with two blocks of size one, `diag(-1, 1)` has both block norms one while
its first block determinant is `-1`. The statement for `M` is transported through `leviIso` with
`characterNorm_comp`, which concerns the norms of character values.

**Relative parameters.** For `x ∈ P(𝔸)` with image in `A_G`, the matrix of `x` is the scalar
`y · 1_n` for an idele `y` (`mem_splitCentre_iff`, which needs `n > 0`; here `n ≥ n_j > 0`).
Its `i`-th block is `y · 1_{n_i}`, so `characterLog F P x (χ_i) = n_i log |y|_𝔸`
(`determinantNorm_scalar`). Hence `∑_i H(χ_i) = n log |y|_𝔸` and the pairing is
`n_j log |y| − (n_j / n) · n log |y| = 0`.

For the last theorem write `relP b = l m` with `m ∈ M(𝔸)` the positive split point of `b`, and
`N_i = log |det m_i|_𝔸`. The point `b` has norm one in `GL_n`, so `|det (l ≫ p)(m)|_𝔸 = 1`
(`mem_normOneSubgroup_iff_determinantNorm`). The determinant of the block diagonal matrix is the
product of the block determinants
(`Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding`), so `∑_i N_i = 0`. The
hypothesis then reads `N_j − (n_j / n) · 0 = 0`, so every `|det m_j|_𝔸 = 1`, and
`characterLog_eq_zero_of_determinantNorm` gives `characterLog F M m = 0`, whence
`characterLog F P (l m) = 0`.

## Sources

The rational block determinant `χ_i(m) = det(m_i)` is a rational character of the Levi; applying
the normalized idelic norm and raising it to the complex power `s_i` gives the analytic twist
factor `|χ_i(m)|_𝔸^{s_i} = |det m_i|_𝔸^{s_i}` that parametrizes the twists
`π[s] = π₁[s₁] ⊗ ⋯ ⊗ π_m[s_m]` of representations of `M = GL(N₁) × ⋯ × GL(N_m)` in
C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, printed pp. 606–607, used for the global induced representations in §II.1, p. 643
(`moeglin-waldspurger-1989-residual-spectrum`). In this module the norm and the logarithm are
taken by `characterLog`, so the height `log |det m_i|_𝔸` is the real logarithm of that factor at
`s_i = 1`. The centred parameters
`χ_j − (n_j / n) ∑_i χ_i` belong to the Library formulation.
