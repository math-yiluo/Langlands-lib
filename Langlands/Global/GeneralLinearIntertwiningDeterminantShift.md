# Determinant twists of block-parabolic intertwining integrals

Module `Langlands.Global.GeneralLinearIntertwiningDeterminantShift`.

Let `B` be a block shape of `GL_n` with parabolic `P`, and let
`determinantParameter F B s = ∑ᵢ sᵢ ⊗ detᵢ` be the character parameter in `X^*(P) ⊗ ℂ` with
exponent `sᵢ` at the `i`-th block determinant (module
`Langlands.Global.Factors.CuspidalPairTwistedSections`). When every exponent equals the same
`y`, this parameter is the restriction of `y · det` from `GL_n` to `P`. So its height power is
`g ↦ |det g|^y` on all of `GL_n(𝔸)`, and it changes an intertwining integral only by that
factor. This is the elementary fact that intertwining operators commute with twists by
characters of the ambient group. Mœglin–Waldspurger use such twists for local intertwining
operators of twisted Speh modules ("à torsion près", "Le spectre résiduel de GL(n)", Ann. Sci.
ÉNS 22 (1989), §I.6, pp. 617 and 623). The corresponding invariance of the normalized
intertwining operator under parameters of an ambient closed subgroup, for unipotent `V` and
`w` a rational point of that subgroup, is
`AdelicGroupPoints.IsIwasawaCompact.intertwiningOperator_add_parameterRestrict` (module
`Langlands.Global.AdelicIntertwiningParameterShift`). This module gives the factor on the
unnormalized intertwining integral for block parabolics of `GL_n`, where the ambient parameter
is written through the block determinants and not as a restricted character of `GL_n`.

## Contents

### Height powers of constant block parameters

In namespace `Langlands.Global.GeneralLinearIntertwiningLevi`, for the Iwasawa decomposition
`isIwasawaCompact_blockParabolic F B` with the standard maximal compact subgroup:

- `characterLog_map_determinantCharacter`: for an adelic point `q` of the scheme block
  parabolic, the logarithmic functional of `GL_n` at the determinant character, evaluated at
  the image of `q`, is `∑ᵢ characterLog q (parabolicBlockCharacter B i)`, i.e.
  `log |det q| = ∑ᵢ log |det qᵢ|`. Proof: `characterLog_parabolicBlockCharacter` and
  `characterNorm_determinantCharacter` express both sides through the idelic norm. The
  identity `determinant g = ∏ᵢ determinant (B.leviProjection A g i)` for `g` in
  `B.parabolic A` (`Langlands.GeneralLinear.determinant_blockParabolic`, module
  `Langlands.Group.GL.BlockDeterminant`), applied to `blockParabolicPointsEquiv`, finishes.
- `heightPower_determinantParameter_const`: for every `g ∈ GL_n(𝔸)`,
  `heightPower (determinantParameter F B (fun _ => y)) g = exp (y · characterLog g det)`, i.e.
  `|det g|^y`. Proof: write `g = q k` (Iwasawa). The height of `g` is the logarithmic
  functional of `q`, and `characterLog` is additive and vanishes on the compact subgroup.
  Apply the previous lemma.

### The determinant shift

- `intertwiningIntegral_add_determinantParameter_const`: let `iU : U → P` be any morphism and
  `j : V → GL_n` a closed subgroup on whose adelic points `characterLog · det` vanishes. Let `w`
  be a rational point, `φ` a function, `λ` a parameter and `y ∈ ℂ`. Then

  `∫ φ_{λ + det-param(y)}(w⁻¹ v g) dv = exp (y · characterLog g det) · ∫ φ_λ(w⁻¹ v g) dv`,

  for the intertwining integral `IsIwasawaCompact.intertwiningIntegral`. Proof: the height
  power is multiplicative in the parameter (`IsIwasawaCompact.heightPower_add'`). By the
  previous lemma, the extra factor at `w⁻¹ v g` is `|det (w⁻¹ v g)|^y`. Now
  `characterLog` is additive, `w` is rational (`innerAdelicPoint_eq_rational`,
  `characterLog_rational`), and `v` lies in the image of `j` (hypothesis). So this factor
  equals `|det g|^y`, and it leaves the integral (`MeasureTheory.integral_const_mul`).
- `characterLog_determinantCharacter_of_isUnipotent`: the hypothesis on `j` holds whenever `V`
  is unipotent (`characterLog_eq_zero_of_isUnipotent`).

### Two blocks: splitting off the line `λ₁`

For the two-block shape `blockShape r t` of sizes `(r + 1, t + 1)` of `GL_N`, `N = r + t + 2`,
with Shahidi's direction `λ₁ = ((t + 1) det₁ - (r + 1) det₂) / N` (`lineParameter`, module
`Langlands.Global.Factors.CuspidalPairSchemeSeries`):

- `ambientExponent r t s₁ s₂ = ((r + 1) s₁ + (t + 1) s₂) / (r + t + 2)`, the average of the
  two exponents weighted by the block sizes.
- `determinantParameter_two_eq`:
  `determinantParameter F (blockShape r t) ![s₁, s₂] = (s₁ - s₂) • λ₁ + determinantParameter F
  (blockShape r t) (fun _ => ambientExponent r t s₁ s₂)`. Both sides are compared coefficient
  by coefficient at `det₁` and `det₂`. For example,
  `(s₁ - s₂)(t + 1)/N + ((r + 1)s₁ + (t + 1)s₂)/N = s₁`.
- `characterLog_determinantCharacter_twoBlockUnipotent`: on the adelic points of the two-block
  unipotent subgroup with block sizes `(t + 1, r + 1)`, `characterLog · det` vanishes. Through
  `GeneralLinearBlockUnipotent.adelicCoordinates` these points are the matrices
  `[[1, Y], [0, 1]]`, of determinant `1` (`GeneralLinear.determinant_blockUnipotent`).
- `blockSwapStandardIntegral_determinantParameter`: for the standard block-swap integral
  `GeneralLinearResidual.blockSwapStandardIntegral F r t f` (module
  `Langlands.Global.GeneralLinearResidualBlockSwapStandardIntegral`),

  `blockSwapStandardIntegral F r t f (determinantParameter F (blockShape r t) ![s₁, s₂]) g =
   exp (ambientExponent r t s₁ s₂ · characterLog g det) ·
   blockSwapStandardIntegral F r t f ((s₁ - s₂) • λ₁) g`.

  So an intertwining integral with arbitrary block exponents `(s₁, s₂)` reduces to the integral
  on the line `s λ₁`, `s = s₁ - s₂`. For spherical cuspidal-pair sections,
  `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul` expresses that integral, on a right
  half-plane and at points integral outside a finite set `S` of places with integrable kernel,
  as the partial pair Euler-product quotient times an integral of the twisted kernel over the
  matrices integral outside `S`.
