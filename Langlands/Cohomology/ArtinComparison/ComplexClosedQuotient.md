# Complex points of a closed immersion as a closed quotient of ringed spaces

Let `i : X ⟶ Y` be a morphism of schemes over `Spec ℂ` whose underlying morphism of schemes is
a closed immersion. This module shows that the map of complex points, with pullback of scalar
holomorphic functions, is a closed quotient morphism of ringed spaces
(`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`). That is the setting of
[Stacks, Tag 08KS]. Consequently direct image of holomorphic modules along it is fully faithful.

## Germs of analytic functions

Holomorphy is the Library's scalar-function notion `IsComplexAnalyticAt`. Near a point, a
function is an analytic function of the values of finitely many regular functions on a Zariski
open.

- `IsComplexAnalyticAt.eventually`: a function complex analytic at `y` is complex analytic at
  all points near `y`. A function analytic at a point is analytic on some neighbourhood of
  that point (Mathlib's `AnalyticAt.eventually_analyticAt`); the values of regular functions
  are continuous (`continuousAt_complexLocalValue`), so this neighbourhood of the outer
  function's argument pulls back to a neighbourhood of `y`; and an equality near `y` holds near
  all nearby points.
- `complexPointToScheme_complexPointMap`: the scheme point under the image of a complex point
  is the image of its scheme point (`complexPointToScheme_naturality`, evaluated at a point).
- `IsComplexAnalyticAt.exists_closedImmersion_extension` is the extension of germs along a
  closed immersion. Let `g` be complex analytic at a complex point `x` of `X`. Then some
  function `G` on the complex points of `Y` is complex analytic at the image of `x`, and `G`
  composed with the map of complex points agrees with `g` near `x`.

  Proof of the extension lemma. Near `x`, `g` is `F (a₁, …, a_m)` with `F` analytic and the
  `a_k` regular on a Zariski open `U` of `X`. The underlying map of `i` is a closed embedding,
  so `U` is the preimage of an open `O` of `Y`. Take an affine open `W ⊆ O` containing the image
  of `x`. Its preimage lies in `U`. Over the affine open `W`, the comorphism of a closed
  immersion is surjective (Mathlib's `Scheme.Hom.app_surjective`). So the restrictions of the
  `a_k` to the preimage of `W` are pullbacks of regular functions `b_k` on `W`. Then
  `G = F (b₁, …, b_m)` works, because values of regular functions are compatible with pullback
  (`complexLocalValue_map`) and with restriction (`complexLocalValue_res`).

## The ringed spaces

`complexRingedSpace R` is the space of complex points of `R` with the sheaf
`complexHolomorphicSheaf R` of scalar holomorphic functions. `complexRingedSpaceMap f` is the
morphism of ringed spaces with underlying map `complexPointMap f` and comorphism given by
`complexHolomorphicSectionsPullback f`.

The ring sheaf of `complexRingedSpace R` is `complexHolomorphicRings R` by definition. The
comorphism of `complexRingedSpaceMap f` is `complexHolomorphicRingMap f`
(`structureSheafHom_complexRingedSpaceMap`). The module direct image
`RingedSpaceModuleAdjunction.modulePushforward` along it is `complexModulePushforward f`
(`modulePushforward_complexRingedSpaceMap`). Both lemmas hold by `rfl`.

## The closed quotient

`isLocallySurjective_complexRingedSpaceMap`: for a closed immersion `i`, pullback of holomorphic
functions along the complex points is locally surjective. Take a holomorphic function `t` on the
preimage of an open `V` and a point `y` of `V`. There are two cases.

- If `y` is the image of `x`, the germ of `t` at `x` extends to a germ `G` at `y` by
  `IsComplexAnalyticAt.exists_closedImmersion_extension`. The map of complex points is an
  embedding (`isClosedEmbedding_schemeClosedPointMap`). So the neighbourhoods of `x` are
  preimages of neighbourhoods of `y` (`IsInducing.nhds_eq_comap`), and there is an open `N ∋ y`
  inside `V` with two properties: `G` is complex analytic at every point of `N`, and `G`
  pulls back to `t` on the preimage of `N`. The restriction of `G` to `N` is the required
  local preimage.
- If `y` is not in the image, which is closed, take the open `V` minus the image. Its preimage
  is empty, and the zero function is a local preimage.

`complexClosedQuotient i` packages the two ringed spaces, the morphism, the closed embedding
(`isClosedEmbedding_schemeClosedPointMap`) and local surjectivity as a
`ClosedQuotientMorphismOfRingedSpaces`. `fullyFaithfulComplexModulePushforward i` is the full
faithfulness half of Tag 08KS
(`ClosedQuotientMorphismOfRingedSpaces.fullyFaithfulModulePushforward`), read as a statement
about `complexModulePushforward i`.

## References

- [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
