# Block determinant heights for the standard parabolic family of `GL_n`

Module `Langlands.Global.GeneralLinearStandardFamilyBlockHeights` computes the logarithmic
heights of the standard parabolics of `GL_n` over a number field `F` in block coordinates. For a
block shape `B = (n₁, …, n_m)` of `n`, the standard parabolic
`P = (family F n).P (blockIndex F n B)` of the standard parabolic family `family F n` (module
`Langlands.Global.GeneralLinearStandardParabolicFamily`) carries the rational characters
`χ_j(p) = det(p_j)`, the determinants of the diagonal blocks. The module shows that the
logarithmic functional of `P` at `χ_j` is `log |det p_j|_𝔸`, so the Iwasawa height `H_P(g)`
has the coordinates `log |det q_j|_𝔸` for any factorization `g = q k` with `q ∈ P(𝔸)` and `k` in
the standard maximal compact subgroup. It then identifies centred combinations of the `χ_j` that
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

- `parabolicIso F B : P ≅ PB`, with `parabolicIso_hom_comp`: `(parabolicIso F B).hom ≫ pB = p`.
- `leviIso F B : M ≅ MB`, with `leviIso_hom_comp`: `(leviIso F B).hom ≫ lB ≫ pB = l ≫ p`.
- `matrixLeviPoint_leviIso`: for `m ∈ M(𝔸)`, the blocks of the image of `m` in `MB(𝔸)` are
  `leviPointsHom B m`.

**Block characters and their logarithms.**

- `blockCharacter F B j : rationalCharacters P` (a definition): the restriction along
  `parabolicIso F B` of the block determinant character `parabolicBlockCharacter B 𝕜 j` of
  `PB`, that is, `p ↦ det(p_j)`.
- `characterLog_blockCharacter`: for `x ∈ P(𝔸)` whose matrix lies in `B.parabolic (Adeles F)`
  (hypothesis `hx`; this holds for every `x`),
  `characterLog F P x (blockCharacter F B j) = log |det q_j|_𝔸`, where `q_j` is the `j`-th
  diagonal block of the matrix of `x` (`B.leviProjection` of it).
- `characterLog_map_blockCharacter`: for `m ∈ M(𝔸)`,
  `characterLog F P (l m) (blockCharacter F B j) = log |det m_j|_𝔸` with
  `m_j = leviPointsHom B m j`.
- `characterLog_blockLevi_eq_zero`: a point of `MB(𝔸)` all of whose blocks have
  `|det|_𝔸 = 1` has `characterLog F MB m = 0`.
- `characterLog_eq_zero_of_determinantNorm`: a point `m ∈ M(𝔸)` with `|det m_i|_𝔸 = 1` for all
  `i` has `characterLog F M m = 0`.

**Heights.**

- `height_blockCharacter`: let `hK : IsIwasawaCompact p (standardCompactPoints F n)`. If
  `g ∈ GL_n(𝔸)` (as a scheme point), `q` is a block upper triangular adelic matrix
  (`q : AdelicBlockParabolic.Full F B`), `k` lies in the standard maximal compact subgroup
  `PrimitiveAdelicHeight.standardCompact F n` and `q k` is the matrix of `g`, then
  `hK.height g (blockCharacter F B j) = log |det q_j|_𝔸` for the `j`-th diagonal block `q_j` of
  `q`.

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

**Isomorphisms.** The ranges of `p` and of `l ≫ p` are the block parabolic and block Levi
subgroup functors of the shape (`range_p_blockIndex`, `range_l_comp_p_blockIndex`), which are
the ranges of `pB` and `lB ≫ pB`. Two closed subgroups with the same range are isomorphic over
the ambient group (`IsClosedSubgroup.sourceIsoOfRangeEq`). `matrixLeviPoint_leviIso` follows
from the injectivity of the block diagonal embedding `B.leviEmbedding`.

**Block characters.** `characterLog` of a restricted character is `characterLog` of the image
point (`characterLog_map`). For `PB`, the logarithm at `parabolicBlockCharacter B 𝕜 j` is
`log |det q_j|_𝔸` (`characterLog_parabolicBlockCharacter`). On the Levi, the block of the image
of `m` in the parabolic is `m_j` (`B.leviProjection_section`). The block determinant characters
of `MB` form a basis of its character group (`blockDeterminantBasis`). If a point of `MB(𝔸)` has
all block determinant norms one, the normalized logarithmic functional `characterLog` vanishes on
this basis, hence (by additivity) on the whole character lattice; equivalently, every rational
character takes a value of idelic norm one at that point. The character values themselves need
not be one: over `ℚ` with two blocks of size one, `diag(-1, 1)` has both block norms one while
its first block determinant is `-1`. The statement for `M` is transported through `leviIso` with
`characterNorm_comp`, which concerns the norms of character values.

**Heights.** The matrix `q` comes from a point `x ∈ P(𝔸)` (`mem_range_map_p_blockIndex_iff`),
`k` from a point of `standardCompactPoints F n`, and `p x · k = g`. Then
`hK.height g = characterLog F P x` (`IsIwasawaCompact.height_eq`), which
`characterLog_blockCharacter` evaluates.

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
`s_i = 1`. The
identification of these characters inside the scheme-theoretic standard parabolic family, the
computation of the Iwasawa height through them and the centred parameters
`χ_j − (n_j / n) ∑_i χ_i` belong to the Library formulation.
