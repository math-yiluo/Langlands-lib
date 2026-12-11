# Additivity of the absolute Frobenius identification on étale sheaves

Let `X` be a scheme of characteristic `p` and `F^{(n)} = X.iterateFrobenius hp hX n` the
absolute `pⁿ`-power Frobenius. The Library's
`EtaleAbsoluteFrobenius.inverseImageFrobeniusIso hp hX n R : I[F^{(n)}] ≅ 𝟭` identifies the
geometric inverse image of étale sheaves of `R`-modules along `F^{(n)}` with the identity. This
module proves that these identifications are compatible with the iterates
`F^{(m + n)} = F^{(m)} ≫ F^{(n)}` (`Scheme.iterateFrobenius_add`). It then derives the pasting
law for the Library's Frobenius coefficients `frobeniusCoefficient` of composite lifts.

## Additivity

- `siteIterateFrobeniusIso hp hX n : 𝟭 ≅ (F^{(n)})^{-1}` on the small étale site. It is the
  identity base change `etaleObjectPullbackId` followed by the package's
  `Etale.overPullbackIterateFrobeniusIso`. Its component at an étale `U ⟶ X` is the relative
  Frobenius `Scheme.relativeIterateFrobenius hp hX n U.hom`
  (`siteIterateFrobeniusIso_hom_app_left`).
- `siteIterateFrobeniusIso_add`: the relative Frobenius maps are compatible with the iterates.
  Read through `etaleObjectPullbackCongr` and `etaleObjectPullbackComp`, the map for `m + n` is
  the map for `n` followed by the map for `m` at the base change along `F^{(n)}`. The proof
  compares the two maps into the iterated fibre product through its projections. It uses
  `Scheme.relativeIterateFrobenius_fst`/`_snd`, the naturality `Scheme.comp_iterateFrobenius`
  of the absolute Frobenius, and `Scheme.iterateFrobenius_add` on `U`.
  `siteIterateFrobeniusIso_add_inv` is the same identity solved for the inverse at `m + n`, by
  the naturality of `siteIterateFrobeniusIso m`.
- `directImageIterateFrobeniusIso_inv_app_hom_app`: the component at `U` of the inverse of the
  Library's `directImageIterateFrobeniusIso` is restriction along the component of
  `(siteIterateFrobeniusIso hp hX n).inv`.
- `directImageIterateFrobeniusIso_add_inv`: the identifications `(F^{(k)})_* ≅ 𝟭` of direct
  images are compatible with the iterates. This is checked on sections, where it is
  `siteIterateFrobeniusIso_add_inv`.
- `conjugateEquiv_inverseImageFrobeniusIso_hom`: `inverseImageFrobeniusIso` is conjugate to the
  inverse of `directImageIterateFrobeniusIso` under the adjunctions `I[F^{(n)}] ⊣ (F^{(n)})_*`.
  This holds by the definition of `inverseImageFrobeniusIso`.
- `inverseImageFrobeniusIso_add_hom`: the identification for `m + n` is
  `inverseImageCongr` for `F^{(m+n)} = F^{(m)} ≫ F^{(n)}`, then the inverse of
  `inverseImageComp`, then the identification for `n` whiskered by `I[F^{(m)}]`, the left
  unitor, and the identification for `m`. The proof applies `conjugateEquiv` and splits the
  composite with `conjugateEquiv_comp`. It computes the conjugates of the five factors with the
  Library's `conjugate_inverseImageCongr`, `conjugate_inverseImageComp`,
  `conjugateEquiv_leftUnitor_hom`, `conjugateEquiv_whiskerRight` and the previous item. It
  checks the resulting identity of direct images on sections, as in
  `directImageIterateFrobeniusIso_add_inv`.

## Frobenius coefficients of composite lifts

- `inverseImageCongr_hom_trans` and `inverseImageFrobeniusIso_hom_eq_of_eq`: transports of
  inverse images compose. The identification depends on the exponent only through the iterate.
- `inverseImageSquare_coefficient_comp`: for `pr : X ⟶ X₀` and squares `F₁ ≫ pr = pr ≫ a`,
  `Fj ≫ pr = pr ≫ b`, `(F₁ ≫ Fj) ≫ pr = pr ≫ c`, take identifications `I[a] ≅ 𝟭`,
  `I[b] ≅ 𝟭`, `I[c] ≅ 𝟭`. Suppose `c = a ≫ b` and the identification for `c` is the composite
  of those for `a` and `b`. Then the coefficient of `F₁ ≫ Fj` is the coefficient of `Fj` pulled
  back along `F₁`, followed by the coefficient of `F₁`. Here the coefficient of a square is
  `inverseImageSquare`, then the identification whiskered by `I[pr]`, then the left unitor. The
  proof uses the naturality of `inverseImageSquare` and the Library's pasting law
  `inverseImageSquare_comp`.
- `EtaleFrobeniusCorrespondenceLefschetz.frobeniusCoefficient_comp`: let `f₀ : X₀ ⟶ Spec k`,
  `k` finite, and let `F₁`, `Fj` lift the first and the `j`-th powers of the model Frobenius.
  Then `frobeniusCoefficient f₀ pr (F₁ ≫ Fj) (j + 1)` is
  `I[pr] ◁ (inverseImageComp Fj F₁)⁻¹`, then the associator, then
  `frobeniusCoefficient f₀ pr Fj j ▷ I[F₁]`, then `frobeniusCoefficient f₀ pr F₁ 1`. It is
  `inverseImageSquare_coefficient_comp` with `a`, `b`, `c` the absolute Frobenius powers of
  exponents `N`, `N j` and `N (j + 1)`, where `N = FiniteField.frobeniusExponent k`. The
  hypothesis on the identifications comes from `inverseImageFrobeniusIso_add_hom` for
  `N (j + 1) = N + N j`.
