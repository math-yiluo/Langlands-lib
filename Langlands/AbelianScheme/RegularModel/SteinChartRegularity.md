# Regularity of the affine Stein chart at a contracted curve

This module proves that a curve of the first kind in a regular model over a
discrete valuation ring can be contracted to a regular point.

## Transport along isomorphisms

`globalSectionsBijective_of_isIso`, `arithmeticGenus_eq_of_isIso` and
`degree_pullback_of_isIso` show that the conditions `H⁰(𝒪) = k`, the
arithmetic genus and the degree of an invertible module are unchanged under an
isomorphism of `k`-schemes. The degree statement is the special case of
`Scheme.Modules.degree_pullback_of_isPullback` for the identity of `Spec k`.

`isIso_pullback_snd_of_isPreimmersion`: let a preimmersion `G` contain the
image of a morphism `j` from a reduced scheme. Then the base change of `G` along
`j` is a surjective preimmersion with closed image, hence a surjective closed
immersion into a reduced scheme, hence an isomorphism.

## Regularity at the Stein point

Let `d` be a `CurveCollapse` of the curve `E = V(J)` in `X`, let `U` be an
affine open neighbourhood of the collapsed point, let `A` be its preimage, and
let `q : A → T = Spec Γ(A, 𝒪)` be the canonical map. Let `w ∈ T` be a point
whose fibre `q⁻¹{w}` has the same underlying set as `E` (hypothesis `hw`, an
equality of sets of points). `CurveCollapse.isRegularLocalRing_steinPoint`
proves that the local ring of `T` at `w` is regular, under the following
hypotheses: `X` is integral and regular, its generic point does not lie over
the closed point, and `E` is a smooth proper curve over `k` with
`H⁰(𝒪) = k`, `dim_k H¹(𝒪) = 0` and conormal degree one. The proof has three
steps.

1. **Flat base change.** Base change `q` along the flat preimmersion
   `g : Spec 𝒪_{T,w} → T`. The flat-base-change clause of
   `stein_universally_closed_factor` shows that the new morphism `q'` still
   induces an isomorphism on global functions. The pullback `J'` of `J` is
   invertible because the base change is flat. Its subscheme `V(J')` is
   isomorphic to `E` by the previous lemma, since every point of `E` lies over
   `w`. The isomorphism carries the curve data, and
   `IsInvertible.nonempty_pullback_toModules_iso` identifies the conormal
   bundles. Next, `V(J')` has the same underlying set as the closed fibre of
   `q'` (the equality `hf` of point sets). A point of the base change lies over
   the closed point of `Spec 𝒪_{T,w}` exactly when its image in `A` lies over
   `w`. The forward direction holds because `g` sends the closed point to `w`.
   The converse holds because `g` is injective on points. By `hw`, the points of
   `A` over `w` are those of `E`. Hence, after localization, the pulled-back
   Cartier divisor `V(J')` is integral with the support of the closed fibre: it
   is the reduced closed fibre. Equality with the scheme-theoretic fibre is
   neither proved nor needed.
2. **Local dimension.** Choose a point `e` of `E` other than its generic point.
   The chain from the generic point of `X` through the generic point of `E` to
   `e` shows that the local ring at `e` has dimension at least two. The theorem
   `exists_cartier_generization_in_basicOpen` then gives a coheight-one
   generization `z` of `e` on which the pulled-back uniformizer does not vanish,
   so `z` is not on `E`. The collapse is injective off `E`
   (`CurveCollapse.eq_of_toSpecΓ_eq`), so the images of the generic point, of
   `z` and of `e` form a strict chain of specializations ending at `w`. Hence
   the local ring at `w` has dimension at least two.
3. **Regularity.** The local criterion
   `isRegularLocalRing_of_projectiveLineCartierFibre` applies to `q'` and `J'`.
   Its fibre hypothesis is the point-set equality `hf`. Inside the criterion,
   ampleness passes from the reduced closed fibre `V(J')` to the
   scheme-theoretic fibre.

## The contraction

`nonempty_verticalCurveContraction_of_firstKind` combines the preceding results.
Suppose the model has a very ample module, and the curve has normal bundle of
degree `-1` over `k` in addition to the hypotheses above.
`nonempty_curveCollapse_of_normal_degree_neg_one` gives a proper collapse.
`CurveCollapse.nonempty_verticalCurveContraction_of_regular_stein` glues the
affine Stein chart of an affine neighbourhood of the collapsed point, and
`CurveCollapse.isRegularLocalRing_steinPoint` supplies the required regularity.
The result is a `VerticalCurveContraction`: a regular target proper over the
base, a closed point whose preimage is the curve, and an isomorphism off it.

This is the contraction of an exceptional curve of the first kind in Stacks
Project, *Resolution of Surfaces*, Lemmas 16.8 and 16.9 (tags 0C2M and 0C2N,
pp. 49–51), for a curve in the special fibre of a regular model over a discrete
valuation ring. Regularity is proved here by base change to the local ring and
the two-generator criterion. The Stacks proof instead uses Lemma 16.4.
