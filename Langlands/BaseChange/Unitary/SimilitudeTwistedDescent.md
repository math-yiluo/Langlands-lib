# Twisted constant-term descent for unramified unitary similitudes

This module proves `UnramifiedSimilitudeTwistedConstantTermDescent D`
(`unramifiedSimilitudeTwistedConstantTermDescent`) for an unramified similitude datum `D` over a
nonarchimedean local field `F` of characteristic zero [Labesse, Astérisque 257 (1999),
pp. 90–91]. Let `P` be a standard Levi shape of the base model with scalar extension `PL`, `γ` a
regular semisimple element of the base standard Levi, `δ` an element of the scalar-extended
standard Levi `M_L` with `D.IsLeviNormOf P γ δ`, and `φ` a Schwartz–Bruhat function on the upper
similitude group `G_L`. Then, for the cyclic action `θ = D.action`:

- the normalized twisted constant term `φ_P` of `φ` is a Schwartz–Bruhat function on `M_L`;
- the twisted centralizer of `δ` in `G_L` is the image of its twisted centralizer in `M_L`, for
  the restricted action `D.leviAction P`;
- the relative discriminant `|D_{G/M}(γ)|` of `γ` over `F` is positive;
- for compatible quotient measures built from Haar measures on the two twisted centralizers
  with the same image in `G_L`, both twisted orbit functions are integrable, and
  `O_{δθ}(φ) = |D_{G/M}(γ)|^{-1/2} O^{M}_{δθ}(φ_P)`.

## The proof

The proof takes `φ_P` to be the normalized twisted constant term. It lies in the Schwartz–Bruhat
space by `normalizedConstantTerm_mem_of_schwartzBruhat`, since `θ` preserves the hyperspecial
subgroup (`action_mem_K`). The centralizer clause is `map_twistedCentralizer_leviAction_eq`. It
uses that `N(δ)` is conjugate to the regular semisimple base change of `γ` by a block-diagonal
unit. Positivity is `relativeDiscriminantAbs_pos` for the base model. It needs the
coefficient conjugation of `D.base` to be nontrivial and the base matrix algebra to be
finite-dimensional over `F`, which follow from `D.quadratic` (`exists_coefficientConjugation_ne`,
`finiteDimensional_matrixAlgebra`).

The remaining clause is `twistedOrbitalIntegral_eq_inv_sqrt_mul_normalizedConstantTerm` (module
`SimilitudeTwistedDescent.Descent`). It is applied to the centralizer and quotient measures that
the two families of regular orbital measures choose at `δ`. Its contracting unit of `L` is the
image of the uniformizer `GroupScheme.SplitTorusValuation.uniformizerUnit F` of `F`. The powers of
the uniformizer tend to zero in the scalars of the base model. The scalars of the upper model
are their images under the continuous coefficient extension (`coefficientExtend_scalar`), so
they tend to zero too. The map `algebraMap F L` is continuous componentwise
(`continuous_componentAlgebraMap`).

## Supporting modules

The modules in `SimilitudeTwistedDescent/` each have their own page:

- `CyclicEtale`, `BaseChangeBasis`, `TwistedDeterminants`: determinants of twisted linear maps
  over the cyclic étale algebra `L` and their norms down to `F`.
- `AutomorphismFiltration`, `RingFiltration`, `RingSupports`, `RingUpperProjection`,
  `RingLayers`, `RingLayerSplitting`, `RingJacobian`: the radical filtration over a commutative
  multiplier ring, its layers, the parabolic modulus as a product of layer determinants, and the
  image of Haar measure under the displacement of an automorphism.
- `TwistedFactors`: the modulus and the twisted Jacobian at a norm of `γ` are those of `γ` over
  `F`.
- `TwistedCentralizer`: `θ` is a homeomorphism, and the twisted centralizer of `δ` lies in the
  Levi.
- `PowerRoots`, `TwistedOrbitClosed`: the twisted orbit of an element with regular semisimple
  norm is closed, so twisted orbit functions are integrable.
- `TwistedRadical`: `θ` on the unipotent radical, its Haar measure, and the twisted automorphism
  `Ad(y⁻¹) ∘ θ⁻¹`.
- `Descent`: the descent formula.
