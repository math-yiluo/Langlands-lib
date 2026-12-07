# Real blocks with a single parameter block as distributional quotients

Write `K = O(n)` (`unitaryCompact ℝ n`). A *distribution transform* `T = distributionTransform ℝ D c ν` is given by finitely many words `D_j` of matrices, coefficients `c_j` and measures `ν_j` on `K`. It acts by `T f(g) = ∑ⱼ c_j ∫_K R(D_j)(f(g ·))(k) dν_j(k)`, where `R(D_j)` is the iterated right derivative along the word `D_j`.

A real Langlands parameter block `d` (`RealBlock`) is either a character block `[c]`, which has rank one, or the induction block of a complex character datum, which has rank two. The module attaches to `d` its ordered list of real characters `realBlockCharacters d`: `[c]` for a character block, and `[cLow d, cHigh d]` for an induction block. It shows that an irreducible admissible block of `GL_n(ℝ)` whose parameter is the single block `d` is the image of the `K`-finite principal series of these characters under a distribution transform with finite measures and skew-symmetric letters. This is the per-block input of the distributional-quotient property `PrincipalSeriesDistributionQuotientFor` and of its induced form for a block shape. It is a direct argument, not taken from a published proof.

## Statements

The ordered characters of a block:

- `realBlockCharacters d`: `[c]` for `d = character c`, and `[cLow d, cHigh d]` for `d = induced d`.
- `realBlockCharacters_perm`: the exponents of `realBlockCharacters d` are a permutation of the support `realBlockSupport d` of `d`.
- `length_realBlockCharacters`: if `realRank [d] = n`, the list has length `n`.

Positional characters of a list of character data:

- `realPositionCharacter_map_character_isCharacter`: for a list `cs` of character data and every position `i`, the positional character `realPositionCharacter (cs.map RealBlock.character) i` is continuous, takes the value `1` at `1` and is multiplicative. Beyond the end of the list it is the trivial character.
- `realPositionCharacter_map_character_get`: at a position `a` inside the list it is `x ↦ (cs.get a).character x`.

Distributional quotients (with the Borel structure on `K`):

- `real_characterBlock_distributionQuotient`: let `b` be an irreducible admissible block of `GL_1(ℝ)` with `IsRealLanglandsParameter b [character c]`. The identity transform (one empty word, coefficient `1`, the Dirac measure at `1`) maps the `K`-finite functions of `principalSeries ℝ 1 (realPositionCharacter [character c])` into the `K`-finite functions of `b`, and onto them.
- `real_singleParameter_distributionQuotient`: let `b` be an irreducible admissible block of `GL_n(ℝ)` with `IsRealLanglandsParameter b [d]`. Then a distribution transform with finite measures and letters `X` satisfying `Xᴴ = -X` maps the `K`-finite functions of the principal series of `realPositionCharacter ((realBlockCharacters d).map RealBlock.character)` into the `K`-finite functions of `b`, and onto them.

The singleton refinement:

- `realCharacterRefinement_space`: for a block shape `B` of `n`, lists `cs k` of character data with `(cs k).length = B.size k`, and a coordinate `p` lying in block `k` at position `i` (`B.indexEquiv.symm p = (k, i)`), the singleton block of `realCharacterRefinement cs hlen` at `p` is the span of `g ↦ realPositionCharacter ((cs k).map RealBlock.character) i (det g)`.

## Proofs

`realBlockCharacters_perm` is reflexivity for a character block. For an induction block, the support is `[exponent (cHigh d), exponent (cLow d)]`, which is the swap of the list. `length_realBlockCharacters` unfolds `realRank` and `RealBlock.rank`.

`realPositionCharacter_map_character_isCharacter` and `realPositionCharacter_map_character_get` are inductions on the list and the position. At the head the positional character is the value in `ℂ` of the continuous homomorphism `ℝ^× → ℂ^×` (`RealCharacterData.character`).

`real_characterBlock_distributionQuotient`. The identity transform fixes every function: the empty word applies no derivative, and integration against the Dirac measure at `1` evaluates at `g · 1 = g`. Write `χ_c` for `RealRankOneStandardModule.characterVector c`, the function `g ↦ c(det g)`. It is a `K`-finite function of the principal series (`characterVector_mem`). Every `K`-finite function `f` of the principal series equals `f(1) χ_c` (`RealRankOneStandardModule.eval_formula`). The parameter gives a nonzero intertwiner `A` into the `K`-finite functions of `b`. Pick `v` with `A v ≠ 0`. By `realRankOneBlock_eval` (module `RankOneBlockCharacter`), every `K`-finite function `h` of `b` satisfies `h(g) = h(1) χ_c(g)`. So `(A v)(1) ≠ 0` and `χ_c = (A v)(1)⁻¹ A v` lies in `b`. Hence both sides are the line spanned by `χ_c`, which gives into and onto.

`real_singleParameter_distributionQuotient` reads off `n` from `length_realBlockCharacters` and the rank condition of the parameter. A character block has `n = 1`, and the statement is `real_characterBlock_distributionQuotient`. An induction block has `n = 2`, and the statement is `real_discreteBlock_distributionQuotient` (module `GLTwoDiscreteRealization`): there `psChar d` is by definition the positional character of `[cLow d, cHigh d]`.

`realCharacterRefinement_space`: the singleton block of the refinement at `p` is the `GL_1` character block of the character at position `i` of `cs k`. By definition its space is the span of `GLOneBlock.detChar` of that character, and `realPositionCharacter_map_character_get` identifies the character with the positional one.
