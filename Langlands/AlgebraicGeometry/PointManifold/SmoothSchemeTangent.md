# Point derivations of stalks from analytic families of points

Let `K` be a complete nontrivially normed field and `X` a scheme over `Spec K`.

`localValue X U a p` is the stalk evaluation `Picard.pointEval X p` of the germ
of a section `a` over an open `U` at an identity-test point `p` whose closed
point image lies in `U`, and `0` otherwise. The lemmas `localValue_of_mem`,
`localValue_of_notMem`, `localValue_add` and `localValue_mul` describe its
values. The lemma `localValue_base` shows that pulled-back base sections
have constant value given by `ΓSpecIso` of the base section, using
`Picard.pointEval_baseMap`. The lemma `localValue_comp`
proves `localValue Y V b (p ≫ f) = localValue X (f⁻¹ V) (f^* b) p` for a
morphism `f : X ⟶ Y`, using `Scheme.Hom.comp_appLE`. `localValue_openOver`
restates `pointEval_germ_openOver`.

Now let `X` be smooth of relative dimension `n`, with the atlas
`smoothSchemePointCharts`, let `E` be a normed space over `K` and
`γ : E → RationalPoint K X` analytic at `0` with `γ 0 = e`.

- `curveDeriv γ U a` is the Fréchet derivative at `0` of
  `y ↦ localValue X U a (γ y)`. Differentiability follows from
  `contMDiffAt_of_pointEval`. The lemma `curveDeriv_eq_of_germ_eq` uses eventual
  equality near `e` to show dependence only on the germ of `a` at the image
  of `e`. The lemmas `curveDeriv_add` and `curveDeriv_mul` give the sum and
  product rules.
- `stalkCurveDeriv γ e v` differentiates a chosen representative of a germ
  in direction `v`. The lemma `stalkCurveDeriv_germ` computes it on germs,
  and `stalkCurveDeriv_germ_add` and `stalkCurveDeriv_germ_mul` give the
  corresponding formulas for sums and products of germs.
- `curveDerivation hX hγ he v` is additive, satisfies Leibniz along
  `Picard.pointEval X e`, and vanishes on base sections. This gives
  `curveDerivationMap`, the `K`-linear map from directions to the Library's
  point derivations at `e`. Its value on the germ of a section `a`, computed
  by `curveDerivationMap_germ`, is
  `fderiv K (fun y => localValue X U a (γ y)) 0 v`.

The lemma `hasMFDerivAt_iff_chart` writes a manifold derivative out of a normed
space as continuity and the Fréchet derivative in the chart at the image.
For `curveDerivationMap_injective`, take a direction that gives the zero
derivation. All directional derivatives of local evaluations along `γ` in
that direction are zero. Transport the family through the local inverse of
an affine open inclusion and its regular atlas. The product rule for the
numerator and nonvanishing denominator of each regular chart coordinate
gives zero derivative of that coordinate in the same direction. The chart
derivative is the composite of the differential of `γ` with the invertible
differentials of the local inverse and
`smoothAffineRationalPointDiffeomorph`. Thus if the differential of `γ` is
injective, so is `curveDerivationMap`.

The theorem `finiteDimensional_derivations` identifies point derivations with
the finite-dimensional `tangentSpaceAtPoint` through
`Picard.tangentDerivationsLinearEquiv`. The theorem
`fieldPointTangentLocalRegularity` also gives equality of its dimension with
that of the cotangent space of the stalk. At a closed rational point, the
regular local ring of the stalk has Krull dimension `n` by
`fieldSmoothClosedPointStalkDimension`. The theorem `finrank_derivations`
uses regularity (`Smooth.isRegularLocalRing_stalkFLT`) to identify this with
the dimension of the point derivations.

This is an internal construction comparing analytic derivatives on points with
the algebraic tangent space at a rational point.
