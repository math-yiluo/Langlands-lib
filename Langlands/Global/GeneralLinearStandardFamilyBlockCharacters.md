# Block determinant characters of the standard parabolic family of `GL_n`

Module `Langlands.Global.GeneralLinearStandardFamilyBlockCharacters` identifies the standard
parabolics of `GL_n` over a number field `F` with the block upper triangular matrix subgroups and
computes their logarithmic heights in block coordinates. For a block shape
`B = (n₁, …, n_m)` of `n`, the standard parabolic `P = (family F n).P (blockIndex F n B)` of the
standard parabolic family `family F n` (module
`Langlands.Global.GeneralLinearStandardParabolicFamily`) carries the rational characters
`χ_j(p) = det(p_j)`, the determinants of the diagonal blocks. The module shows that the
logarithmic functional of `P` at `χ_j` is `log |det p_j|_𝔸`, so the Iwasawa height `H_P(g)` has
the coordinates `log |det q_j|_𝔸` for any factorization `g = q k` with `q ∈ P(𝔸)` and `k` in the
standard maximal compact subgroup. The field `F` may lie in any universe (`F : Type u`), as in
the modules `Langlands.Global.GeneralLinearStandardParabolicFamily` and
`Langlands.Global.GeneralLinearStandardFamilyCompact` it builds on. The module
`Langlands.Global.GeneralLinearStandardFamilyBlockHeights` continues it for fields in `Type`.

## Setting and notation

`J = blockIndex F n B` is the standard index of the block shape, `P`, `M`, `p : P ⟶ GL_n` and
`l : M ⟶ P` are the standard parabolic, its standard Levi and their inclusions in the family.
`PB = blockParabolicScheme (Fin n) 𝕜 wt` and `MB = blockLeviScheme (Fin n) 𝕜 wt` are the block
parabolic and block Levi group schemes of `GL_n` defined by matrix conditions, with
`wt = blockShapeWeight B`, the inclusion `pB : PB ⟶ GL_n` and `lB = blockLeviInclusion F B`.
For a group scheme `H` over `F`, `characterLog F H x` is the additive map `χ ↦ log ‖χ(x)‖` on
rational characters, where `‖·‖` is the idelic norm. `|det m|_𝔸` is written
`determinantNorm F k m` for `m ∈ GL_k(𝔸)`, and `blockDeterminantNorm F B j q` is this norm of
the `j`-th block of a block Levi point `q`. `leviPointsHom B m` is the tuple of blocks of a
point `m` of the standard Levi.

## Main declarations

**Identification with the matrix subgroups.**

- `parabolicIso F B : P ≅ PB`, with `parabolicIso_hom_comp`: `(parabolicIso F B).hom ≫ pB = p`.
- `leviIso F B : M ≅ MB`, with `leviIso_hom_comp`: `(leviIso F B).hom ≫ lB ≫ pB = l ≫ p`.

**Block characters and their logarithms.**

- `blockCharacter F B j : rationalCharacters P` (a definition): the restriction along
  `parabolicIso F B` of the block determinant character `parabolicBlockCharacter B 𝕜 j` of `PB`,
  that is, `p ↦ det(p_j)`.
- `characterLog_blockCharacter`: for `x ∈ P(𝔸)` whose matrix lies in `B.parabolic (Adeles F)`
  (hypothesis `hx`; this holds for every `x`),
  `characterLog F P x (blockCharacter F B j) = log |det q_j|_𝔸`, where `q_j` is the `j`-th
  diagonal block of the matrix of `x` (`B.leviProjection` of it).
- `characterLog_map_blockCharacter`: for `m ∈ M(𝔸)`,
  `characterLog F P (l m) (blockCharacter F B j) = log |det m_j|_𝔸` with
  `m_j = leviPointsHom B m j`.

**Heights.**

- `height_blockCharacter`: let `hK : IsIwasawaCompact p (standardCompactPoints F n)`. If
  `g ∈ GL_n(𝔸)` (as a scheme point), `q` is a block upper triangular adelic matrix
  (`q : AdelicBlockParabolic.Full F B`), `k` lies in the standard maximal compact subgroup
  `PrimitiveAdelicHeight.standardCompact F n` and `q k` is the matrix of `g`, then
  `hK.height g (blockCharacter F B j) = log |det q_j|_𝔸` for the `j`-th diagonal block `q_j` of
  `q`.

## Proofs

**Isomorphisms.** The ranges of `p` and of `l ≫ p` are the block parabolic and block Levi
subgroup functors of the shape (`range_p_blockIndex`, `range_l_comp_p_blockIndex`), which are the
ranges of `pB` and `lB ≫ pB`. Two closed subgroups with the same range are isomorphic over the
ambient group (`IsClosedSubgroup.sourceIsoOfRangeEq`).

**Block characters.** `characterLog` of a restricted character is `characterLog` of the image
point (`characterLog_map`). For `PB`, the logarithm at `parabolicBlockCharacter B 𝕜 j` is
`log |det q_j|_𝔸` (`characterLog_parabolicBlockCharacter`). On the Levi, the block of the image
of `m` in the parabolic is `m_j` (`B.leviProjection_section`).

**Heights.** The matrix `q` comes from a point `x ∈ P(𝔸)` (`mem_range_map_p_blockIndex_iff`),
`k` from a point of `standardCompactPoints F n`, and `p x · k = g`. Then
`hK.height g = characterLog F P x` (`IsIwasawaCompact.height_eq`), which
`characterLog_blockCharacter` evaluates.

## Sources

The rational block determinant `χ_i(m) = det(m_i)` is a rational character of the Levi; applying
the normalized idelic norm and raising it to the complex power `s_i` gives the analytic twist
factor `|χ_i(m)|_𝔸^{s_i} = |det m_i|_𝔸^{s_i}` that parametrizes the twists
`π[s] = π₁[s₁] ⊗ ⋯ ⊗ π_m[s_m]` of representations of `M = GL(N₁) × ⋯ × GL(N_m)` in
C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1, printed pp. 606–607, used for the global induced representations in §II.1, p. 643
(`moeglin-waldspurger-1989-residual-spectrum`). In this module the norm and the logarithm are
taken by `characterLog`, so the height `log |det m_i|_𝔸` is the real logarithm of that factor at
`s_i = 1`. The identification of these characters inside the scheme-theoretic standard parabolic
family and the computation of the Iwasawa height through them belong to the Library
formulation.
