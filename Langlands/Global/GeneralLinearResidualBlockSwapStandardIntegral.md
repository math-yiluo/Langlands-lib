# The block-swap intertwining integral for the standard unipotent inclusions

Throughout, `F` is a number field, `N = r + t + 2`, and `GLG` is the group scheme
`GL_N` over `F`. The upper parabolic with blocks of sizes `r + 1` and `t + 1` is the
group scheme `P = blockParabolicScheme (Fin N) F (blockShapeWeight (blockShape r t))`
with its inclusion `blockParabolicHom`, and
`isIwasawaCompact_blockParabolic F (blockShape r t)` is its Iwasawa decomposition for
the standard maximal compact subgroup. `GeneralLinearGroupPoints.adelicHomeomorph F N`
is the multiplicative homeomorphism from the adelic points of `GLG` to `GL_N(𝔸)`.

The theorem `exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul` of the
module `GeneralLinearResidualBlockSwapScheme` evaluates the block-swap intertwining
integral, under analytic hypotheses, for scheme morphisms `iU : U ⟶ P` and
`j : V ⟶ GLG` such that the group scheme `V` is affine, `j` is a closed immersion, the
image of the composite `iU ≫ blockParabolicHom` in `GLG` is the two-block unipotent
subgroup functor with block sizes `(r + 1, t + 1)`, and the image of `j` is the one with
block sizes `(t + 1, r + 1)`. Equal images alone do not give the closed-immersion
condition. This module supplies the inclusions the Library already provides, proves
both image equalities, provides the affineness and closed-immersion instances for the
target, and records the resulting formula.

## Weights of the unipotent radical

For a weight `e : Fin N → ℤ`, the subgroup functor `blockUnipotent (Fin N) R e` of
`GL_N` over a commutative ring `R` consists of the invertible matrices whose entry at
`(i, j)` is the entry of the identity matrix whenever `e i ≤ e j`. The weight
`twoBlockWeight (hab_blockSwap r t)` is `1` on the first `r + 1` coordinates and `0` on
the last `t + 1`. The weight `blockShapeWeight (blockShape r t)` is `0` on the first
block and `-1` on the second.

`blockUnipotent_twoBlockWeight_eq_blockShapeWeight R` states

```
blockUnipotent (Fin N) R (twoBlockWeight (hab_blockSwap r t))
  = blockUnipotent (Fin N) R (blockShapeWeight (blockShape r t)).
```

The proof computes the first weight as the second plus `1` at every coordinate. It
identifies the coordinates of the two blocks of `blockShape r t` with the first `r + 1`
and the last `t + 1` coordinates (`Shahidi.twoBlocks_index_first`,
`Shahidi.twoBlocks_index_second`). The two weights then order the coordinates in the
same way, and `blockUnipotent_le_of_le` gives both inclusions.

## The image of the unipotent radical

`AdelicBlockEisensteinGeometry.blockUnipotentInclusion F (blockShape r t)` is the
scheme inclusion of the unipotent radical
`blockUnipotentScheme (Fin N) F (blockShapeWeight (blockShape r t))` into `P`.
`range_blockUnipotentInclusion_comp` states that the image of its composite with
`blockParabolicHom` in `GLG` is the subgroup functor
`blockUnipotent (Fin N) F (twoBlockWeight (hab_blockSwap r t))`. The composite is the
inclusion of the unipotent radical into `GLG` (`blockUnipotentInclusion_comp`), its
image is the block-unipotent subgroup functor of the parabolic's weight
(`isRepresentedBy_blockUnipotent`), and the previous theorem changes the weight.

## Definition

`blockSwapStandardIntegral F r t f lam g` is

```
(isIwasawaCompact_blockParabolic F (blockShape r t)).intertwiningIntegral
  (blockUnipotentInclusion F (blockShape r t))
  (blockUnipotentHom (Fin N) F (twoBlockWeight (hba_blockSwap r t)))
  (blockSwapPoint (hab_blockSwap r t)) f lam g,
```

the group-scheme block-swap intertwining integral of a function `f` on the adelic
points of `GLG` at a complex character parameter `lam` of `P` and an adelic point `g`.
The source unipotent group is the unipotent radical of `P` with its inclusion into `P`.
The target unipotent group is the two-block unipotent subgroup scheme with block sizes
`(t + 1, r + 1)` with its inclusion `blockUnipotentHom` into `GLG`. That group scheme is
affine and its inclusion is a closed immersion (`isClosedSubgroup_blockUnipotentHom`).

## The integral on the line `s λ₁`

`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul` supplies the two inclusions
of the definition as `iU` and `j`, both image equalities, and the affineness and
closed-immersion instances for the target. It retains the analytic hypotheses of
`exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul`:

- the additive adele quotient of `F` is compact;
- cuspidal realizations `T`, `T'` of ranks `r + 1` and `t + 1` with spectral
  presentations `D`, `D'`, a spectral presentation `Dd` of `dualRealization T'`, and a
  finite set `S` of finite places containing the exceptional sets of `D`, `D'` and
  `Dd`;
- `IsSection T T' φ` and `IsSphericalSectionOutside T T' S φ` for a function `φ` on
  `GL_N(𝔸)`.

It concludes that there is a real `σ` such that for every complex `s` with
`σ < Re s` and every adelic point `g` of `GLG` whose matrix `g'` lies in `GL_N(𝒪_w)` at
every finite place `w ∉ S`, if `blockSwapTwistedKernel φ s g'` is integrable for
`rectangleMeasure F (t + 1) (r + 1)`, then

```
blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
    (s • lineParameter F r t) g
  = partialBlockSwapScalar D D' hD hD' s *
      ∫ Y in integralOutside F r t S, blockSwapTwistedKernel φ s g' Y
        ∂rectangleMeasure F (t + 1) (r + 1).
```

Here `blockSwapSchemeSection F r t φ` is `φ` composed with `adelicHomeomorph F N`.
`blockSwapTwistedKernel φ s g' Y = φ_s(w u'(Y) g')` is the ordinary block-swap kernel,
where `w = openCellWeyl F r t` and `u'(Y) = [[I_(t+1), Y], [0, I_(r+1)]]`.
`partialBlockSwapScalar D D' hD hD' s` is the quotient of the partial pair Euler
products at `s` and `s + 1` over the places outside `S`. `integralOutside F r t S` is
the set of adelic matrices whose entries are integral at every finite place outside
`S`.

The proof applies `exists_intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul`
to these two inclusions. The image condition for the source composite is
`range_blockUnipotentInclusion_comp`, and the one for the target is
`isRepresentedBy_blockUnipotent`. The target instances come from
`isClosedSubgroup_blockUnipotentHom`. It gives that the inclusion is a closed immersion
and that the structure morphism of the target group scheme to the spectrum of `F` is
affine. Since that spectrum is affine, the target group scheme is affine
(`isAffine_of_isAffineHom`).

## Sources

The block-swap intertwining operator and its normalization by the quotient of partial
Rankin–Selberg Euler products at `s` and `s + 1` follow C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22
(1989), §I.1 pp. 606–607 and §II.3 p. 647. The comparison of the weights and of the
unipotent inclusions is internal to the Library.
