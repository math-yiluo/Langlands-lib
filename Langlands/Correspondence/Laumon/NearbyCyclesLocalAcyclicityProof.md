# Local acyclicity and the vanishing of nearby cycles

`Langlands.Henniart.Laumon.locallyAcyclicNearbyVanishing` proves
`Langlands.Henniart.Laumon.LocallyAcyclicNearbyVanishingStatement`. The proof uses the
finite-coefficient comparison to express the restricted nearby cycles as the pro-étale image of
an étale complex. It proves that this étale complex is zero by computing its geometric stalks.
[Statement and sources](NearbyCyclesLocalAcyclicity.md)

## The geometric generic fibre and its stalks

Write `Y = strictChart ι f`, let `p : Y ⟶ X` be the chart projection, and put `F = p^* G` on
`Y_ét`. The proof uses `algebraicTraitNearbyModel ι f`, with generic field `algebraicGenericClosure k`.
The two Cartesian squares defining its generic projection `j` compose to give the square over
`Spec (algebraicGenericClosure k) ⟶ endStrictTrait k`. Thus `j` is affine, so it is quasi-compact
and quasi-separated. Let `i : V ⟶ Y` be the composite of the given open inclusion and the
special-fibre projection. The étale complex to be tested is `Li^* Rj_* (j^* F)[0]`.

For a geometric point `x` of `V`, set `s = x ≫ i`. The image of `s` in `endStrictTrait k` lies
over the closed point because its prime ideal contains the kernel of the residue map. The target
is the spectrum of a strictly henselian local ring. The universal property of strict
localization gives a section of the structural projection at the image of `s`. Pointed uniqueness
makes that section its inverse. The isomorphism between the two strict henselization models
identifies this projection with `Scheme.strictHenselizationStructuralMap`.

`exists_strictFibreIso` uses that base isomorphism to lift the geometric generic point into the
strict localization of the base. Pasting pullback squares identifies the variety of vanishing
cycles for this test point with the strict-local base change of `j` at `s`. The isomorphism is over
`Y`, so the pullbacks of the underlying abelian sheaf of `F` correspond. The composition of
pullback with the stalk functor and its compatibility with forgetting the module structure give
that this abelian sheaf has zero stalk at `s`.

`subsingleton_cohomology_of_locallyAcyclic` identifies the abelian sheaf cohomology used by the
stalk formula with the derived global cohomology of the variety of vanishing cycles. In degree
zero the local-acyclicity map identifies global sections with the zero stalk. In positive degrees
the local-acyclicity hypothesis directly gives zero cohomology. Compatibility of inverse images
with forgetting the module structure lets `isZero_etaleNearbyStalk` apply
`Etale.isZero_leftDerivedUpperStar_rightDerivedLowerStar_of_subsingleton_sheafH` to the degree-zero
sheaf `j^* F`. This strict-local stalk formula gives zero for the derived stalk of `Rj_* (j^* F)[0]`
at `s`. Composition of derived inverse images identifies it with the stalk at `x` of the
restricted complex. The derived geometric-stalk criterion applied to the map to zero gives the
vanishing on `V`.

## Comparison with the chart nearby cycles

`isIso_nearbyGenericFibreComparison` identifies nearby cycles over `endGenericClosure k` with
those over `algebraicGenericClosure k`. It uses invariance under the universal homeomorphism
induced by this purely inseparable extension. The proof applies this isomorphism before
restricting to `V` and composes the inverse images along the special fibre and the open inclusion.

Each derived inverse image commutes with the finite-coefficient equivalence and with the
étale-to-pro-étale comparison. Since the étale inverse images are exact, the inverse images along
`p` and `j` send the corresponding degree-zero sheaves to degree-zero sheaves. For `Rj_*`, the
proof composes `finiteCoefficientDerivedLowerStarIso` with
`ProEtale.rightDerivedLowerStarMapDerivedCategoryObjIso`. The comparison applies because `j` is
quasi-compact and quasi-separated and the generic input is in degree zero. The resulting
isomorphism identifies the image of the restricted chart nearby cycles under the
finite-coefficient equivalence with the pro-étale inverse image of the zero étale complex. The
equivalence reflects zero objects. The proof uses finiteness of `T` for this comparison. The
invertibility of `ringChar k` in `T` is unused by the proof.
