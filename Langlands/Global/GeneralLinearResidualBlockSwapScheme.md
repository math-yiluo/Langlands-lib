# The group-scheme block-swap integral as the ordinary twisted kernel integral

Throughout, `F` is a number field, `N = r + t + 2`, and `GLG` is the group scheme
`GL_N` over `F`. `GeneralLinearGroupPoints.adelicHomeomorph F N` is the
multiplicative homeomorphism from the adelic points of `GLG` to the adelic matrix
group `GL_N(𝔸)`. The upper parabolic with blocks of sizes `r + 1` and `t + 1` is the
group scheme `blockParabolicScheme (Fin N) F (blockShapeWeight (blockShape r t))`
with its inclusion `blockParabolicHom`, and
`isIwasawaCompact_blockParabolic F (blockShape r t)` is the Iwasawa decomposition
for the standard maximal compact subgroup.

The module compares two models of the same integral. The group-scheme model is the
intertwining integral `IsIwasawaCompact.intertwiningIntegral` of the Library,
`∫ φ_λ(w⁻¹ v g) dv` over the target unipotent radical, for the twist
`φ_λ = φ · m_P^λ` by a complex character parameter `λ`. The matrix model is the
ordinary block-swap kernel `blockSwapTwistedKernel φ s g Y = φ_s(w u'(Y) g)` with
`φ_s = φ · H^s` (`Oneplace.twisted`), where `w = openCellWeyl F r t`,
`u'(Y) = openCellUnipotent F r t Y = [[I_(t+1), Y], [0, I_(r+1)]]` and `H^s` is the
height power `heightPower F r t s` of the cuspidal-pair Eisenstein series.

## Definition

`blockSwapSchemeSection F r t φ` is the function `g ↦ φ (adelicHomeomorph F N g)`
on the adelic points of `GLG`, for a function `φ` on `GL_N(𝔸)`.

## Matrices of the rational points

- `hab_blockSwap r t` and `hba_blockSwap r t` are the identities
  `(r + 1) + (t + 1) = N` and `(t + 1) + (r + 1) = N`.
- `adelicHomeomorph_adelicCoordinates_symm Y`: for an adelic `(t + 1) × (r + 1)`
  matrix `Y`, the adelic point of the two-block unipotent subgroup with block sizes
  `(t + 1, r + 1)` whose coordinates
  (`GeneralLinearBlockUnipotent.adelicCoordinates`) are `Y` has the matrix
  `openCellUnipotent F r t Y`. Both are the block matrix `[[1, Y], [0, 1]]`
  reindexed along `Fin (t + 1) ⊕ Fin (r + 1) ≃ Fin N`, so after the comparison of
  points with matrices the two sides agree entrywise by definition.
- `adelicHomeomorph_innerAdelicPoint_permPoint n w`: for a permutation `w` of
  `Fin n`, the adelic point of the rational permutation point `permPoint F w` has the
  matrix `permGL (Adeles F) w`, whose `(a, b)` entry is `1` if `a = w b` and `0`
  otherwise. The proof passes from points over the adeles to points over the global
  sections of their spectrum (`affinePointsEquiv_eq_map_pointsEquiv`), evaluates the
  constant point there (`pointsEquiv_constantPoint_permPoint`) and maps the
  permutation matrix back (`map_permGL`).
- `blockSwap_eq_openCellPermutation j`: the permutation
  `Automorphic.blockSwap (hab_blockSwap r t)` of `Fin N`, which exchanges the blocks
  and sends `i < t + 1` to `r + 1 + i` and `t + 1 + j` to `j`, takes the same values
  as `openCellPermutation r t`, the permutation of Shahidi's block Weyl element
  reindexed to size `N` (`openCellPermutation_val`).
- `adelicHomeomorph_blockSwapPoint_inv`: the inverse of the adelic point of the
  rational point `blockSwapPoint (hab_blockSwap r t)`, the permutation point of the
  inverse of the block exchange, has the matrix `openCellWeyl F r t`. By the two
  previous items its matrix is the permutation matrix of the block exchange, and
  `openCellWeyl_eq_permutation` writes `w` as the permutation matrix of
  `openCellPermutation r t`; `permutation_entry` compares the entries.

## The integrand

`blockSwapMatrixIntegrand_eq_blockSwapTwistedKernel φ s g Y` states

```
blockSwapMatrixIntegrand (hab_blockSwap r t) hK (hba_blockSwap r t)
    (blockSwapSchemeSection F r t φ) (s • lineParameter F r t) g Y
  = blockSwapTwistedKernel φ s (adelicHomeomorph F N g) Y,
```

with `hK = isIwasawaCompact_blockParabolic F (blockShape r t)`, for every complex
`s`, adelic point `g` of `GLG` and adelic `(t + 1) × (r + 1)` matrix `Y`. Here
`lineParameter F r t` is the direction `λ₁ = ((t + 1) det₁ - (r + 1) det₂) / N` of
the line of parameters, and `blockSwapMatrixIntegrand` is the parameter twist of the
section at `w_pt⁻¹ v(Y) g`, where `w_pt` is the adelic point of `blockSwapPoint` and
`v(Y)` the point of the target unipotent subgroup with coordinates `Y`.

The proof unfolds the parameter twist to `φ · m_P^(s λ₁)`, replaces the scheme height
power by `H^s` of the matrix (`heightPower_eq_schemeHeightPower`), uses that
`adelicHomeomorph F N` is multiplicative, and inserts the matrices of `w_pt⁻¹` and
`v(Y)` from the previous section.

## The intertwining integral

`exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul` assumes:

- the additive adele quotient of `F` is compact (`[CompactSpace (AdeleQuotient F)]`);
- cuspidal realizations `T`, `T'` of ranks `r + 1` and `t + 1` with spectral
  presentations `D`, `D'`, a spectral presentation `Dd` of `dualRealization T'`, and
  a finite set `S` of finite places containing the exceptional sets of `D`, `D'` and
  `Dd`;
- `IsSection T T' φ` and `IsSphericalSectionOutside T T' S φ` for the function `φ`
  on `GL_N(𝔸)`;
- group schemes `U` and `V` with morphisms `iU : U ⟶ P` into the parabolic and
  `j : V ⟶ GLG`, `V` affine and `j` a closed immersion, such that the image of
  `iU ≫ blockParabolicHom` is the two-block unipotent subgroup with block sizes
  `(r + 1, t + 1)` and the image of `j` is the one with block sizes `(t + 1, r + 1)`.

It concludes that there is a real `σ` such that for every complex `s` with
`σ < Re s` and every adelic point `g` of `GLG` whose matrix `g'` lies in
`GL_N(𝒪_w)` at every finite place `w ∉ S` (`Oneplace.comp F N w g' ∈ localIntegral F N w`),
if the kernel `blockSwapTwistedKernel φ s g'` is integrable for
`rectangleMeasure F (t + 1) (r + 1)`, then

```
hK.intertwiningIntegral iU j (blockSwapPoint (hab_blockSwap r t))
    (blockSwapSchemeSection F r t φ) (s • lineParameter F r t) g
  = partialBlockSwapScalar D D' hD hD' s *
      ∫ Y in integralOutside F r t S, blockSwapTwistedKernel φ s g' Y
        ∂rectangleMeasure F (t + 1) (r + 1).
```

Here `rectangleMeasure F (t + 1) (r + 1)` is the Haar measure on the adelic
`(t + 1) × (r + 1)` matrices for which the quotient by the principal matrices has
volume one, `partialBlockSwapScalar D D' hD hD' s` is the quotient of the partial pair
Euler products at `s` and `s + 1` over the places outside `S`, and
`integralOutside F r t S` is the set of adelic matrices whose entries are integral at
every finite place outside `S`.

The proof rewrites the intertwining integral as the integral of
`blockSwapMatrixIntegrand` over `rectangleMeasure F (t + 1) (r + 1)`
(`intertwiningIntegral_blockSwap_matrix`), identifies the integrand with the twisted
kernel by the previous theorem, and applies
`exists_integral_blockSwapTwistedKernel_eq_partialBlockSwapScalar_mul` to the
additively left-invariant measure `rectangleMeasure F (t + 1) (r + 1)`.

## Sources

The block-swap intertwining operator and its normalization by the quotient of partial
Rankin–Selberg Euler products at `s` and `s + 1` follow C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22
(1989), §I.1 pp. 606–607 and §II.3 p. 647. The comparison of the group-scheme and
matrix models is internal to the Library.
