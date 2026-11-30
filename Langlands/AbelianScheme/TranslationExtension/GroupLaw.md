# The birational group law of a model with the translation extension property

The module `Langlands.AbelianScheme.TranslationExtension.GroupLaw` constructs an
`R`-birational group law (`Langlands.AlgebraicGeometry.BirationalGroupLaw`) on a smooth
separated scheme `X` over a discrete valuation ring `R` with an isomorphism
`e : B.X ≅ X_K` from an abelian variety `B` over the fraction field `K` to its generic
fibre, assuming `Langlands.AbelianScheme.TranslationExtensionProperty R K B X e`. This
follows the proof of Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §4.3,
Proposition 5, printed pp. 107–108 (literature ID
`bosch-lutkebohmert-raynaud-1990-neron-models`; printed page `p` is PDF page `p + 7`),
which extends the group law of `X_K` by translating with the universal points of `X`.

## Construction

Fix self-translation data (`Langlands.AbelianScheme.TranslationExtension.SelfTranslation`)
`L₁ : MulTranslation e` for `(x, y) ↦ x · y` and `L₂ : InvTranslation e` for
`(x, y) ↦ x⁻¹ · y`; `hop₁₂` and `hop₂₁` record that these operations are inverse to each
other in the second variable.

- `leftDomain` is the image in `X ×_R X` of `L₁.Φ⁻¹(L₂.V)`; by
  `isOpenImmersion_of_restrict_inverse` and `SelfTranslation.restrict_comp_eq`, `L₁.Φ` is
  an open immersion on it.
- `domain` is `leftDomain ∩ swap⁻¹(leftDomain)`, where `swap` is `(x, y) ↦ (y, x)`, and
  `mul` is `L₁.t` restricted to `domain`. Every good point of `X ×_R X` lies in `domain`
  (`mem_domain_of_isGood`).
- `leftTranslation_eq` identifies the universal left translation `(x, y) ↦ (x, x y)` with
  `L₁.Φ` on `domain`, so it is an open immersion (`isOpenImmersion_leftTranslation`).
- Commutativity: `homOfLE_t_eq_swapLift_t` shows `t(x, y) = t(y, x)` on `domain`, by
  `ext_of_generic` and the commutativity of `B` (`AbelianScheme` extends
  `CommGroupScheme`). Hence the universal right translation `(x, y) ↦ (x y, y)` is
  `swap ∘ L₁.Φ ∘ swap` on `domain` (`rightTranslation_eq`) and is an open immersion
  (`isOpenImmersion_rightTranslation`).
- `mem_range_leftTranslation` and `mem_range_rightTranslation`: every good point lies in
  the images of both universal translations, by `SelfTranslation.exists_Φ_eq_of_isGood`.
- `mul_gen`: on points over `Spec K`, `bpt (m(x, y)) = bpt x · bpt y`.
- Associativity: `Q` is the scheme of pairs `((x, y), (y, z))` of points of `domain`,
  `α₁` and `α₂` send them to `(x y, z)` and `(x, y z)`, and `assocDomain` is the open
  subscheme of `Q` where both lie in `domain`. `β₁_mul_eq_β₂_mul` shows
  `(x y) z = x (y z)` there, by `ext_of_generic` and associativity in `B`; `assoc_law`
  deduces the associativity clause of `BirationalGroupLaw` for arbitrary `T`-valued
  points by lifting them to `assocDomain`.

`birationalGroupLaw L₁ L₂` assembles these data; the density clauses follow from
`fibreGenerizationDense_of_isGood`.

## Result

`exists_birationalGroupLaw e hTE`: if `X` is smooth and separated over `Spec R` and has the
translation extension property, there is a `BirationalGroupLaw X.hom` `m` such that every
point of `X ×_R X` over the generic point of `Spec R` lies in the domain of `m` and in the
images of both universal translations, and on points over `Spec K` the law `m` is the group
law of `B` transported by `e`.
