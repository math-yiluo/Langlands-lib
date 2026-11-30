# The Swan conductor vanishes where the sheaf is lisse

Module `Langlands.Correspondence.Laumon.UnramifiedCompletionSwan`, namespace
`Langlands.Henniart.Laumon`. Laumon 1987, (2.1.5), p. 154, calls a representation of the Galois
group of a henselian trait unramified when inertia acts trivially. At a point where a sheaf is
lisse the local monodromy is unramified, hence tame of slope zero, and its Swan conductor is zero
(Laumon (2.1.4), p. 154; Raynaud, Bourbaki exposé 286, §1, Proposition 1(b)). This module proves
`UnramifiedCompletionSwanStatement` (stated in `LocalTermsInputs`), the vanishing of
`completionSwan` at every closed point of a lisse open, for every `PointCompletionChoice`
(`unramifiedCompletionSwan`). The proof derives it from `BoundaryStalkInertiaStatement`
(`unramifiedCompletionSwan_of_boundaryStalkInertia`), which the Library proves as
`boundaryStalkInertia` in `BoundaryMonodromyProof`.

## Swan conductor and wild inertia

Let `K` be a non-archimedean local field with separable closure `Ω` and `f : H →* Gal(Ω/K)`.

- `ladicSwan_eq_zero_of_wildInertia`: if every `h` with `f h` in the wild inertia group acts
  trivially on the finite representation `A`, then `ladicSwan f A = 0`. Slope summands of
  negative slope are zero by definition and the slope-zero summand has weight zero. A summand of
  positive slope `μ` lies in the coinvariant kernel of the upper ramification group `G^μ`
  (`slopeSummand_le_ker`). That group lies in wild inertia, so the kernel is spanned by vectors
  `g v - v = 0`.

## Completion data and inertia

- `PlaceCompletionDatum.restrictScalars_mem_inertia`: let `D` be a completion datum at a place
  `Q`, and let `σ` be in the absolute inertia group of `κ((t))`. Then the image of `σ` under the
  Galois isomorphism of `D`, viewed as a `K(C)`-automorphism of `K(C)^sep`, lies in the inertia
  group of `Q`. For `b` in the integral closure, `b ∈ Q` exactly when the valuation of `ι b` is
  less than one (the integrality clause of `D`). Moreover `ι (φ σ b - b) = σ (ι b) - ι b`, which
  has valuation less than one for `σ` in inertia (`sub_lt_one_of_mem_absoluteInertia`).
- `completionSwan_eq_zero_of_inertia`: if every element of the decomposition group of `Q` whose
  restriction lies in the inertia group of `Q` acts trivially on the local monodromy
  `boundaryMonodromy C U ℓ W F Q`, then `completionSwan U ℓ F D = 0` for every completion datum
  `D` at `Q`. Wild inertia lies in inertia (`localWildInertia_le_absoluteInertia`), so the
  previous two results apply.
- `FiniteRepresentation.representation_eq_one_of_equiv_restrict`: if `A` is equivalent to the
  restriction of `B` along `φ` and `φ g` acts trivially on `B`, then `g` acts trivially on `A`.

## Stalks at places above a point of the lisse open

Let `C` be an integral scheme, `U` a nonempty open, `W` an affine open and `Q` a maximal ideal
of the integral closure `B` of `Γ(C, W)` in `K(C)^sep`, lying over the prime of `z ∈ W`.

- `ker_algebraMap_algebraicClosure_quotient`: for a maximal ideal `Q` of an `R`-algebra `B`, the
  kernel of `R → (B/Q)^alg` is the contraction of `Q`.
- `placeGeometricPoint_apply`: the geometric point `Spec (B/Q)^alg → C` over `Q`
  (`placeGeometricPoint`) has image `z`. The prime of `Γ(C, W)` it defines is that kernel.
- `placeGeometricPointLift`: for `z ∈ U` this geometric point factors through `U`.
- `finrank_placeDirectImageStalk`: for `z ∈ U`, the stalk of `j_* F` at the geometric point over
  `Q` (`placeDirectImageStalk`), for the inclusion `j : U → C`, has the dimension of the stalk of
  `F` at the lifted point. Pullback along the lift of `j_* F` is the pullback along `j` followed
  by pullback along the lift, and the counit `j^* j_* F → F` is an isomorphism for the open
  immersion `j`.
- `finrank_genericMonodromy`: the generic monodromy of `F` has the dimension of the stalk of `F`
  at the geometric point `Spec (AlgebraicClosure (K(C)^sep)) → Spec (K(C)^sep) → Spec K(C) → U`.
  This is `fieldGeometricPoint K(C) K(C)^sep` (`FieldMonodromy`), whose source is the spectrum
  of the algebraic closure of `K(C)^sep`, followed by `curveGenericPoint`. The generic monodromy
  is the stalk at `fieldGeometricPoint K(C) K(C)^sep` of the pullback of `F` along
  `curveGenericPoint`. Pullback along the composite is the composite of the pullbacks
  (`adicUpperStarComp`).
- `finrank_placeDirectImageStalk_eq`: for `z ∈ U` the two dimensions agree, since the stalks of
  a lisse sheaf at all geometric points of the integral scheme `U` have the same dimension
  (`IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq`).
- `genericMonodromy_eq_one_of_mem_inertia`: assume `BoundaryStalkInertiaStatement`. Let `C` be
  an integral curve, smooth of relative dimension one over a finite field `k` with `ℓ`
  invertible in `k`, and let `z ∈ U` be a closed point. Then the inertia group of `Q` acts
  trivially on the generic monodromy. The statement embeds `placeDirectImageStalk` into the
  generic monodromy, with image the inertia invariants. The source is finite-dimensional of the
  same dimension as the target, so the embedding is onto and every vector is invariant.

## The vanishing

- `natCast_ne_zero_of_ringChar_ne`: a prime `ℓ` different from the characteristic of a finite
  field `k` is nonzero in `k`. The characteristic of `k` is a prime dividing `ℓ` otherwise.
- `unramifiedCompletionSwan_of_boundaryStalkInertia`: `BoundaryStalkInertiaStatement` implies
  `UnramifiedCompletionSwanStatement`. Let `c` be a completion choice at a closed point `z ∈ U`.
  The statement identifies the local monodromy at `c.Q` with the restriction of the generic
  monodromy. Every element of the decomposition group whose restriction lies in the inertia
  group therefore acts trivially on the local monodromy. `completionSwan_eq_zero_of_inertia`
  concludes. The points of `X.left.finitePoints` are closed (`Scheme.Hom.finitePoints_eq_closedPoints`).
- `unramifiedCompletionSwan`: `UnramifiedCompletionSwanStatement` holds. It is
  `unramifiedCompletionSwan_of_boundaryStalkInertia` applied to `boundaryStalkInertia`.
