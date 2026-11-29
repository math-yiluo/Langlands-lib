# Formally étale charts, étale morphisms and flatness

The module `Langlands.AlgebraicGeometry.FormallyEtaleChartFlat` collects ring-level facts
about affine charts of étale, open-immersion and smooth morphisms. It also gives a criterion
for a morphism to be étale, hence flat, in terms of formally étale ring maps on affine charts,
and names that chart condition by the predicate `HasFormallyEtaleAffineCharts`. All
declarations are in the namespace `Langlands.Scheme`. For `f : X ⟶ Y`, affine opens `U` of
`Y` and `V` of `X` with `e : V ≤ f ⁻¹ᵁ U`, the chart map is `(f.appLE U V e).hom`, the ring
homomorphism `Γ(Y, U) → Γ(X, V)`.

## Charts

- `appLE_formallyEtale_of_etale`: if `f` is étale, every chart map is formally étale. Mathlib's
  `Scheme.Hom.etale_appLE` says the chart map is étale, and an étale algebra is formally étale
  by definition (`Algebra.Etale.formallyEtale`).
- `appLE_formallyEtale_of_isOpenImmersion`: the same for an open immersion, which is étale by
  a Mathlib instance.
- `appLE_formallySmooth_of_smooth`: if `f` is smooth, every chart map is formally smooth
  (`Scheme.Hom.smooth_appLE` and `RingHom.Smooth.formallySmooth`).
- `ringHom_etale_holdsForLocalizationAway`: the localization map `R → R[1/r]` is an étale
  ring homomorphism (`Algebra.Etale.of_isLocalizationAway`).

## The criterion

`etale_of_formallyEtale_appLE` takes the following data:
- morphisms `φ : X ⟶ Y`, `fX : X ⟶ T`, `fY : Y ⟶ T` with `φ ≫ fY = fX`, where `fX` is locally
  of finite presentation and `fY` locally of finite type;
- for every point `x` of `X`, affine opens `D` of `Y` and `G` of `X` with `x ∈ G` and
  `G ≤ φ ⁻¹ᵁ D` such that `(φ.appLE D G h).hom` is formally étale.

It concludes that `φ` is étale, and `flat_of_formallyEtale_appLE` concludes that `φ` is
flat.

The proof first shows that `φ` is locally of finite presentation, by
`Langlands.AlgebraicGeometry.locallyOfFinitePresentation_of_comp` (module
`Langlands.AbelianScheme.TorsionFiniteEtale`) applied to `φ ≫ fY = fX`. So each chart map
`φ.appLE D G h` is of finite presentation (`Scheme.Hom.finitePresentation_appLE`). Being
formally étale as well, it is étale, since `Algebra.Etale` is formally étale and of finite
presentation. Étaleness of a morphism can be checked on affine charts around each point of the
source. This is Mathlib's `HasRingHomProperty.iff_exists_appLE`, whose hypothesis that étale
ring maps are stable under composition with localizations away from an element follows from
`RingHom.Etale.stableUnderComposition` and `ringHom_etale_holdsForLocalizationAway`. Flatness
follows because étale morphisms are smooth and smooth morphisms are flat (Mathlib instances).

## The chart predicate

`HasFormallyEtaleAffineCharts φ` is the proposition used as hypothesis above: every point
`x` of `X` lies in an affine open `G` with `G ≤ φ ⁻¹ᵁ D` for an affine open `D` of `Y`, such
that `(φ.appLE D G h).hom` is formally étale.

- `hasFormallyEtaleAffineCharts_of_etale`: an étale morphism has formally étale affine
  charts. Affine opens form a basis of `Y` and of `X`, so the point `φ x` has an affine
  neighbourhood `D`, and `x` an affine neighbourhood `G` inside `φ ⁻¹ᵁ D`. The chart map is
  formally étale by `appLE_formallyEtale_of_etale`.
- `etale_of_hasFormallyEtaleAffineCharts` and `flat_of_hasFormallyEtaleAffineCharts` restate
  `etale_of_formallyEtale_appLE` and `flat_of_formallyEtale_appLE` with this predicate.
- `etale_iff_hasFormallyEtaleAffineCharts`: under the hypotheses of the criterion
  (`φ ≫ fY = fX`, `fX` locally of finite presentation, `fY` locally of finite type), `φ` is
  étale exactly when it has formally étale affine charts.

## Provenance

The module is an internal assembly of Mathlib's affine-local description of étale, smooth
and locally finitely presented morphisms. It is the scheme-level form of the step "étale,
in particular flat" in the argument recalled on the page of
`Langlands.AbelianScheme.OmegaMinimalOpenStatement` (Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §4.3, with the Jacobian criterion §2.2, Corollary 10): once the chart
maps of `(pr₁, v)` are known to be formally étale, the morphism is étale and hence flat.
