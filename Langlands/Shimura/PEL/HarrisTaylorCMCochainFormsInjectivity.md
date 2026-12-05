# Injectivity of the global-form map on the Harris CM tower

`cmHarrisCochainCohomologyMap_injective` proves that the global-form map
`cmHarrisCochainCohomologyMap` is injective in every degree at a small level `U`
when every nonzero element of the underlying algebra `A` is a unit. The real
similitude group has positive multiplier, as required to construct the map.
Its source is the relative cohomology of the Harris norm-one pair with
coefficients in `Forms ⊗ Wχ`. Here `Forms` consists of level-fixed automorphic
forms of character `χ`, and `Wχ` consists of coefficient vectors of character
`χ⁻¹` in `Wℂ = ℂ ⊗_K W`. Its target is the cohomology of global equivariant
forms on the ball cover at `U`.

## Detecting exactness on each component

The proof uses the correspondence between invariant differential forms and
relative cochains with coefficients in `C^∞(Δ \ G¹) ⊗ Wℂ`. Borel and Wallach,
*Continuous cohomology, discrete subgroups, and representations of reductive
groups*, 2nd ed. (2000), Chapter VII, 2.3–2.5, pp. 140–141, give this correspondence
and its compatibility with the differentials. Borel and Jacquet, *Automorphic
forms and automorphic representations* (1979), §4.3, p. 195, use the restriction
of an adelic automorphic form to a real variable at fixed finite-adelic point.
The proof applies the invariant-form correspondence to these restrictions on
the Harris ball.

Fix a finite-adelic point `g` and restrict a global form to the slice at `g`.
The lattice `Δ(1, g)` acts on this slice through the cover group, with the
finite label fixed. Consequently the restricted form is smooth and satisfies
the `Δ(1, g)`-equivariance equation for the coefficient action. This is
`slice_mem_harrisInvariantForms`.

In degree zero a cocycle with zero global-form class has zero global form and
therefore zero slice. In positive degree its global form is the exterior
derivative of a global equivariant form. The restriction of that primitive is
invariant under `Δ(1, g)`. The Library's `harrisFormCochain` and its differential
identity turn the restricted primitive into a relative primitive. These two
cases prove `cmHarrisSliceTensor_cohomologyMap_eq_zero`.

For a real frame `t`, write `t` as the product of its norm-one part and the
positive split scalar `s = √ν(t)`. The slice at `(t, g)` is the left translate
of the slice at `(1, g)` by the norm-one part, multiplied by `χ(s)`.
Left translation is defined on the smooth quotients because it conjugates
`Δ(t, g)` into `Δ(1, g)`. It intertwines the compact action and the complex Lie
action, which are both defined from right translation. After tensoring with the
coefficient inclusion, the change of frame is a scalar times a composition
of intertwiners. Linearity and functoriality of relative cohomology pass the
vanishing to the slice at `(t, g)`.

## Detecting the relative class

`exists_cmHarrisCharacterCoefficientRetraction` constructs a retraction of
`Wχ → Wℂ` by projecting onto the integral central weights whose positive
scalar characters agree with `χ⁻¹`. The internal direct sum of weight spaces
comes from `cmHarrisCoefficientCentralWeights`. Every excluded weight
projection of a vector in `Wχ` is zero, since there is a positive scalar on
which that weight and `χ⁻¹` have distinct eigenvalues. The norm-one compact
and Lie actions preserve the weight spaces, so the projection is an
intertwiner.

The division hypothesis supplies a finite compact component atlas
`cmHarrisCompactComponents`. Restriction to its components is the sum of the
individual slice restrictions followed by inclusions into the family of
smooth quotients. The same identity holds for tensor intertwiners and hence
for their induced cohomology maps. All component classes of a cocycle whose
global form is exact vanish by the slice argument. With the coefficient
retraction, `cmHarrisComponentRestriction_cohomologyMap_injective` applies
to the atlas restriction and gives vanishing of the original class.
