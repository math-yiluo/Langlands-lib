# Regular functions vanishing near a complex point vanish on a Zariski neighbourhood

Module `Langlands.Cohomology.ArtinComparison.AnalyticVanishingZariski`, namespace
`Langlands.Cohomology.ArtinComparison`. It turns analytic vanishing into algebraic vanishing on a
smooth complex scheme `R`. The argument combines three ingredients:

- the identity theorem on the complex manifold of complex points
  (`Langlands.AlgebraicGeometry.PointManifold.closedPoint_mem_of_isPreconnected`);
- connectedness of the complex points of a connected smooth scheme
  (`connectedSpace_complexPoints_of_smooth`);
- the Jacobson property of schemes of finite type over `ℂ`.

## Results

- `exists_rationalPoint_openOver_lift`: a rational point whose closed point lies in an open
  subscheme `W` factors through `W`.
- `exists_le_res_eq_zero_of_eventually_localValue_eq_zero`: let `f` be a family of regular
  functions on an open `U`, and `p₀` a rational point of `U`. If the values `localValue` of
  every `f j` vanish at all rational points near `p₀`, then there is a Zariski open
  neighbourhood `W ⊆ U` of `p₀` on which every `f j` restricts to zero. The neighbourhood does
  not depend on the family.
- `exists_le_res_eq_zero_of_eventually_complexLocalValue_eq_zero` is the same statement with the
  hypothesis on `complexPoints R`, through the homeomorphism between the two point spaces.

## Proof

Let `z` be the closed point of `p₀`. Choose an open `V` containing `z` on which `R` is smooth
of a fixed relative dimension `n` (`exists_affineOpen_smoothOfRelativeDimension`). Choose an
irreducible open `W₁` containing `z`; one exists because the stalks of a smooth scheme are
domains (`exists_isIrreducible_open_nhds`). Put `W = W₁ ∩ V ∩ U` and let `T` be the open
subscheme on `W`. `T` is smooth of relative dimension `n` and irreducible, so its complex points
form a connected complex manifold.

Fix one `f j` and restrict it to `T`. Apply the identity theorem to the identity map of the
points of `T`, with the Zariski-closed set the complement of the basic open of the restriction.
On the open set of points near `p₀` the values vanish, so every point of `T` lies outside the
basic open. A closed point of `W ∩ D(f j)` would come from a rational point of `T` at which the
value of `f j` is nonzero (`mem_basicOpen_iff_localValue_ne_zero`). Hence `W ∩ D(f j)` has no
closed points, and is empty because `R` is Jacobson. Since `R` is reduced, being smooth over
`ℂ`, the restriction of `f j` to `W` is zero.
