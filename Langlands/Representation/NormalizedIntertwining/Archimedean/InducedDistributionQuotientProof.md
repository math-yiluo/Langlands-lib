# Parabolic induction of distributional quotients

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof`.

The module proves the Library proposition `InducedDistributionQuotient`
(module `InducedDistributionQuotient`): for `F = ℝ` and `F = ℂ`, a block shape `B` of `N`, blocks
`π_i`, characters `χ_{i,a}` of `Fˣ` (continuous, unital, multiplicative) and distribution
transforms `T_i = distributionTransform F (D i) (c i) (ν i)` (finite measures, skew-Hermitian
letters) mapping the `K_i`-finite functions of the principal series
`principalSeries F N_i (χ i)` into and onto the K-finite functions of `π_i`, and singleton blocks
`π̃_p` spanned by `g ↦ χ_{i,a}(det g)` for the coordinate `p = (i, a)`, the Levi product
transform `Q = leviDistributionTransform B D c ν` maps `I(π̃, s̃)_K` into `I(π, s)_K`, commutes
there with every right derivative `R(X)`, and maps `I(π̃, s̃)_K` onto `I(π, s)_K`, where
`s̃_p = s_i`.

## Main statements

- `detCharacterHom n η h1 hmul`: for a unital multiplicative `η : Fˣ → ℂ`, the homomorphism
  `g ↦ η(det g)` from `GL_n(F)` to `ℂˣ`; `detCharacterHom_apply` evaluates it.
- `inducedDistributionQuotientFor_of_kExtension hKext`: `InducedDistributionQuotientFor F` holds
  for every `F` (`ℝ` or `ℂ`) with the extension property `KExtensionFor F` of module
  `PrincipalSeriesKExtension`.
- `inducedDistributionQuotient : InducedDistributionQuotient`: the proposition over `ℝ` and over
  `ℂ`, from `kExtension_real` and `kExtension_complex`.

## Proof

Fix the data and the hypotheses of `InducedDistributionQuotientFor F`, with the Borel
σ-algebras on the unitary groups. For the coordinate `p` let `χt_p = detCharacterHom` of
`χ_{i,a}`, `(i, a) = B.indexEquiv.symm p`. Then

- `χt_p` lies in the space of `π̃_p`, since that space is spanned by `g ↦ χ_{i,a}(det g)`;
- every K-finite vector `v` of `π̃_p` is a multiple `a · χt_p`, so `v(g) = χt_p(g) v(1)`
  (using `χ_{i,a}(1) = 1`);
- `χt_{B.index l c}(x · 1) = χ_{l,c}(x)`, since the determinant of the `1 × 1` scalar matrix `x`
  is `x`.

These are the hypotheses on the characters in `leviDistributionTransform_mem_inducedKFinite`
(module `LeviTransformInduced`), which gives the first conjunct, and in
`exists_leviDistributionTransform_eq` (module `LeviTransformSurjective`), which with `hKext`
gives the second.
