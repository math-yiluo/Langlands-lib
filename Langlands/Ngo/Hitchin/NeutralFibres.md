# Exceptional fibres of a neutral inclusion in a family

This module supplies the curve-specific geometry in the proof of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 4.10.2, pp. 71–72.
There the quotient `π₀(J)` of the group scheme by its neutral component is a
sheaf supported at finitely many points of the curve, with stalk at `v` the
group of components of the fibre at `v`. Here the support is described
intrinsically, and the sections, comparisons and component labels needed over an
arbitrary parameter scheme are constructed.

Throughout, `X` is a scheme over `Spec k` and `i : J ⟶ K` a homomorphism of
commutative group schemes over `X.left` with `h : NeutralInclusion i`.

## The exceptional set

`exceptionalSet i` is the set of points `v` of `X.left` such that the fibre
`K.toGrp.X.hom ⁻¹' {v}` is not contained in the image of `i`. No open set is
chosen in its definition.

- `fibre_subset_range`: if `i` is a relative identity component and the residue
  fibre of `K` at `s` is connected, the whole fibre over `s` lies in the image.
  The fibre is the image of the fibre inclusion `fiberι`. The preimage of the
  image of `i` under that inclusion is the identity component of the residue fibre
  (`preimage_range_inclusion_eq_identitySet`), which is everything when the fibre
  is connected.
- `exceptionalSet_finite_closed` and `finite_exceptionalSet`: when `X.left` is
  irreducible and Noetherian, the exceptional set is finite and consists of closed
  points. By the previous item it lies in the complement of the nonempty open set
  given by `NeutralInclusion.connected`. Since the topological Krull dimension is
  at most one, that complement is finite and its points are closed
  (`IsOpen.finite_compl_of_topologicalKrullDim_le_one`,
  `IsOpen.isClosed_singleton_of_mem_compl`).

## Rational points and sections

From here on `k` is algebraically closed and `X.hom` is locally of finite type.

- `rationalPoint h v : Spec (.of k) ⟶ X.left` is the rational point at the closed
  point `v`, given by `pointOfClosedPoint`. It is a section of `X.hom`
  (`rationalPoint_comp`), its image is `{v}` (`range_rationalPoint`), and it is a
  closed immersion because it is a section of a morphism to the one-point scheme
  `Spec k` (`isClosedImmersion_of_comp_eq_id`).
- For a parameter `S` over `Spec k`, `fibreSection h v S : S.left ⟶ (family X S).left`
  is the map `S.left → S.left ×_k X.left` with components the identity and
  `S.hom ≫ rationalPoint h v`.
- `fibreSection_isPullback`: the section is the base change of `rationalPoint h v`
  along the projection `(family X S).hom`. This is the pasting of the trivial
  square over `rationalPoint h v ≫ X.hom = 𝟙` with the defining pullback square of
  the family (`IsPullback.of_right`). Hence `fibreSection h v S` is a closed
  immersion, and its image is the full fibre of the family over `v`
  (`range_fibreSection`, by `range_of_isPullback`).
- `pairwise_disjoint_range_fibreSection`: sections at different exceptional points
  have disjoint images, since they are preimages of distinct points.
- `fibreSection_naturality`: the sections commute with base change of the
  parameter along any `p : T ⟶ S`.
- `fibreSection_parameter`: at a rational point `s` of `S`, the section restricts
  to `rationalPoint h v` followed by the inclusion `parameterFiber X s` of the
  copy of the curve over `s`.

Both identities follow by comparing the two components of the pullback.

## The subgroup away from the exceptional fibres

`mem_range_of_forall_not_mem`: a point of the group `K` pulled back to the family
that lies over no section `fibreSection h v S` lies in the image of the pulled-back
homomorphism. By `overPullback_isPullback` and `range_of_isPullback`, that image is
the preimage of the image of `i` under the projection to `K`. The projected point
lies over the image `z` of the point in `X.left`, and `z` is not exceptional;
otherwise the point would lie over `fibreSection h z S`. Hence the whole fibre of
`K` over `z` lies in the image of `i`.

## Labels of components on an exceptional fibre

`sectionGroupIso` identifies the pullback of the family's group along
`fibreSection h v S` with the constant family over `S` of the fibre of `K` at the
rational point. It composes the two comparisons `Descent.pullbackComparison` for
`fibreSection h v S ≫ (family X S).hom = S.hom ≫ rationalPoint h v`.
`sectionGroupIso_fst` records that it is compatible with the projections to `K`;
the proof uses `pullbackComparison_hom_fst` and `pullbackComparison_inv_fst`.

`mark_nonempty`: for `K` affine and locally of finite type over `X.left`, every
bundle `Q : Bun X K.toGrp S` has a `Mark` on the section `fibreSection h v S`
relative to the image of the pulled-back homomorphism. The fibre of `K` at the
rational point is affine and locally of finite type over `k`, so it has the
finite étale quotient `componentQuotient` by its identity component. Pull it back
along `S.hom` (`QuotientData.pull`) and transport it along `sectionGroupIso`
(`QuotientData.transport`). This gives a quotient whose kernel is the preimage of
the identity component of the fibre. By `closedRange`, that identity component is
the preimage of the image of `i`. With `sectionGroupIso_fst` this kernel becomes
the preimage of the image of the pulled-back homomorphism. `markExists` then
produces the mark.
