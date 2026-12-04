# Relative induction of a block cover into a covered Levi

Setting: `F` is a nonarchimedean local field, `σ` a central 2-cocycle on `GL_N(F)` with
values in the `n`-th roots of unity, with splitting data `D`, and `(n : F) ≠ 0`.
`I ⊆ J` are root subsets of `GL_N`, with covered standard Levis `M̃_I ⊆ M̃_J`
(`kpStandardLevi`). The block shape of `J` (`kpRootShape N J`) has a refinement `S`
whose flattening is the block shape of `I` (hypothesis `hI`). The covers `κ i`, the
pairing `H`, the integer `c` and the comparison `m` (a map of extensions from
`blockLeviCocycle (kpRootShape N J) κ H c` to `σ` over the identity of the coefficients
and the Levi embedding) are as in `KPMergedBlockInclusion`, with splitting data `Dᵢ i`
for the twisted block covers. `j` is a block of `J`, `σⱼ` its twisted cover, and `I₂` a
root subset of `GL` of the size of block `j` whose block shape is `S j` (hypothesis
`hI₂`). Relative inductions are the Library's `kpLeviInduction` (normalized parabolic
induction from `M̃_I` to `M̃_J` through the covered parabolic).

## Declarations

- `closedHalfCharacter_congr`: the positive half modulus depends only on the subgroups,
  not on how equal subgroups are written.
- `inducingRepresentation_apply`: the inducing representation of a semidirect
  decomposition `P = M ⋉ U` acts at `p` by the half modulus of `p` times the action of the
  Levi projection of `p`.
- `mergedBlockInclusion J₂`: the inclusion of block `j` (`coveredLeviBlockInclusion`)
  restricted to a covered standard Levi `M̃_{J₂}` of the block cover, as a homomorphism
  into `M̃_J`.
- `mergedBlockInclusion_mem_kpStandardLevi`, `mergedBlockLeviInclusion`,
  `coe_mergedBlockLeviInclusion`: the inclusion carries `M̃_{I₂}` into `M̃_I`; the
  restricted homomorphism `M̃_{I₂} →* M̃_I`.
- `mergedBlockInclusion_mem_kpStandardParabolic_iff`: an element of the block cover lies
  in the covered parabolic `P̃_I` after inclusion exactly when it lies in `P̃_{I₂}`.
- `mergedBlockInclusion_mem_kpStandardUnipotent`: the inclusion carries the lifted
  radical `Ũ_{I₂}` into `Ũ_I`.
- `mergedBlockInclusion_projection`: for `I₂ ⊆ J₂`, the Levi projection of
  `P̃_I ∩ M̃_J` at the image of `q ∈ P̃_{I₂} ∩ M̃_{J₂}` is the image of the Levi
  projection of `q`.
- `mergedBlockInclusion_closedHalfCharacter`: if moreover `M̃_{J₂}` is the whole block
  cover (`hJ₂`), the half modulus of `P̃_I ∩ M̃_J` at the image of `q` equals the half
  modulus of `P̃_{I₂} ∩ M̃_{J₂}` at `q`. Both sides reduce to the Levi; the left side is
  rewritten through the refinement to the half modulus of the inner parabolic
  (`refinedCoveredHalfCharacter_coveredLeviBlockInclusion`), and the right side is
  transported from `M̃_{J₂}` to the whole block cover.
- `exists_injective_mergedBlockIntertwiner`: assume that every block of `J` other than
  `j` is unrefined (`hsingle`), `I₂ ⊆ J₂`, `M̃_{J₂}` is the whole block cover, `X` is a
  smooth representation of `M̃_I`, `Y` an irreducible smooth representation of
  `M̃_{I₂}`, and `h : Y → X` an injective linear map with
  `h(Y(g) w) = X(ι g) h(w)` along `mergedBlockLeviInclusion`. Then there is an injective
  intertwiner from `i^{J₂}_{I₂} Y` to the restriction of `i^J_I X` along
  `mergedBlockInclusion`.

## Proof of the main theorem

The intertwiner is `Induction.homExtensionIntertwining` of the module
`HomomorphismExtension`, with `P = P̃_I ∩ M̃_J`, `Q = P̃_{I₂} ∩ M̃_{J₂}`, the inducing
representations of the two decompositions, and the map `h`. Its hypotheses are checked
as follows.

- `ι⁻¹(P) = Q` is `mergedBlockInclusion_mem_kpStandardParabolic_iff`.
- Compatibility of `h` with the inducing representations combines
  `mergedBlockInclusion_projection`, `mergedBlockInclusion_closedHalfCharacter` and the
  equivariance of `h`.
- `M̃_J = P · ι(M̃_{J₂})`: by `exists_refinedLevi_mul_coveredLeviBlockInclusion` every
  element of `M̃_J` is an element of the flattened covered Levi, which is `M̃_I`, times an
  image.
- Smoothness uses `homExtension_smooth_of_presentation` with `T` the product of the
  covered determinant-power subgroups of the blocks of `J` and `π` the Library's
  `coarsePowerProjection`, an open map onto the open covered power subgroup
  (`localAmbientPowerPresentation_isOpenQuotientMap`). A tuple `y` is split into its
  block `j` (giving `α y` in the block cover) and the tuple `β₀ y` with trivial block
  `j`, whose image lies in `M̃_I` and commutes with the image of block `j`
  (`commute_blockCoverLift_coveredLeviBlockInclusion`). On the open subgroup where the
  half modulus is trivial and the image of `β₀ y` fixes `h(w₀)` for a nonzero `w₀`, it
  fixes all of `h(Y)`: `Y` is spanned by the orbit of `w₀` since it is irreducible, and
  the image of `β₀ y` commutes with the image of `M̃_{I₂}`.
- Injectivity is `Induction.homExtension_injective`.

## Origin

The map is a Mackey-type comparison for the single double coset
`(P̃_I ∩ M̃_J) \ M̃_J / ι(M̃_{J₂})`. It serves to transfer reducibility from the cover of one block to
a covered Levi, for the reducibility of adjacent pairs (Kaplan, Lapid and Zou,
doi:10.1090/ert/659, Proposition 6.10(2)) on which the segment formulas of their
Proposition 7.2 rely; the block inclusions are those of their §4.2 and the relative
normalization that of §5.1. The modulus comparison is the product formula for relative
moduli of a refinement.
