# Constant-term descent for unramified unitary similitudes

This module proves `UnramifiedSimilitudeConstantTermDescent D`
(`unramifiedSimilitudeConstantTermDescent`) for an unramified similitude datum `D` over a
nonarchimedean local field `F` of characteristic zero [Labesse, Astérisque 257 (1999),
pp. 90–91]. Let `γ` be an element of a standard Levi `M` of `G = D.base.G` that is regular
semisimple in `G`, and let `f` be a Schwartz–Bruhat function on `G`. Then:

- the normalized constant term `f_P` of `f` is a Schwartz–Bruhat function on `M`;
- the centralizer of `γ` in `G` is the image of its centralizer in `M`;
- the relative discriminant `|D_{G/M}(γ)|` is positive;
- for compatible quotient measures built from Haar measures on the two centralizers with the
  same image in `G`, both orbit functions are integrable, and
  `O_γ(f) = |D_{G/M}(γ)|^{-1/2} O^M_γ(f_P)`.

## The proof

The proof takes `f_P` to be the normalized constant term. It lies in the Schwartz–Bruhat
space by `normalizedConstantTerm_mem_of_schwartzBruhat`, applied with the identity twist,
which preserves `K`. The centralizer clause is `map_twistedCentralizer_eq`, and positivity
is `relativeDiscriminantAbs_pos`. Both need the coefficient conjugation of `D.base` to be
nontrivial and the matrix algebra to be finite-dimensional over `F`. These follow from the
rank-two condition `D.quadratic` (`exists_coefficientConjugation_ne`,
`finiteDimensional_matrixAlgebra`).

The remaining clause is `orbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm` (module
`SimilitudeOrbitalDescent.Descent`). It is applied to the centralizer and quotient measures
that the two families of regular orbital measures choose at `γ`. Its contracting unit is the
uniformizer `GroupScheme.SplitTorusValuation.uniformizerUnit F`, whose powers tend to zero
(`tendsto_uniformizerUnit_pow_zero`), transported to the scalars of `D.base` by the
continuous embedding `D.base.scalar`.

## Supporting modules

The modules in `SimilitudeOrbitalDescent/` each have their own page:

- `Iwasawa`, `IwasawaMeasure`: the factorization `G = M N K` and the volume-one Haar measure
  of `G` as the image of the product of those of `M`, `N` and `K`.
- `Supports`, `DeterminantSplitting`, `LayerSplitting`, `DiscriminantFactorization`: the
  block supports of the matrix algebra, and the factorization of the relative discriminant
  into layer determinants.
- `RegularCommutant`: the centralizer of a regular element of `M` lies in `M`, and the
  layer determinants of `1 - Ad(γ⁻¹)` are nonzero.
- `RadicalFiltration`, `RadicalLayers`, `RadicalJacobian`: the filtration of `N` by block
  distance, its layer coordinates, the parabolic modulus as a product of layer determinants,
  and the Jacobian of `u ↦ (x⁻¹ u x)⁻¹ u`, with `|D_{G/M}(x)| = δ_P(x) J(x)²`.
- `ConstantTermSchwartz`: the normalized constant term of a Schwartz–Bruhat function is
  Schwartz–Bruhat.
- `Descent`: the descent formula for a similitude model.

The module `SimilitudeRegularOrbitClosed` proves that the conjugacy class of a regular
semisimple similitude is closed. Orbit functions at such elements are therefore integrable.
