# Homomorphisms with local sections and smooth kernel are smooth

The module `Langlands/GroupScheme/LocalSectionSmooth.lean` proves that a
homomorphism `q : G ⟶ Q` of group schemes over a scheme `S` is smooth when its
kernel is smooth over `S` and `q` has a section over an open neighbourhood of
every point of `Q`. The kernel need not be flat a priori and no flatness of `q`
is assumed: over an open `U` carrying a section `s`, `q` is a base change of
the projection `G ×_S ker q ⟶ G`, which is smooth. This is an internal
derivation from the Library's kernel-pair square
`Langlands.GroupScheme.KernelPair.isPullback_scheme` and Mathlib's locality of
smoothness on the target. All declarations are in the namespace
`Langlands.GroupScheme`.

## Declarations

- `exists_isPullback_morphismRestrict_of_section`: for an open `U` of `Q` and
  `s : U ⟶ G` with `s ≫ q = U.ι`, the restriction `q ∣_ U` of `q` to
  `q⁻¹(U) ⟶ U` is the pullback of the first projection
  `G ×_S ker q ⟶ G` along `s`.
- `smooth_of_local_sections`: if `(kernel q).X.hom` is smooth and every point
  `a` of `Q` lies in an open `U` with a section `s : U ⟶ G`,
  `s ≫ q = U.ι`, then the underlying morphism of schemes of `q` is smooth.
- `surjective_of_local_sections`: a morphism of schemes `f : X ⟶ Y` with a
  section over an open neighbourhood of every point of `Y` is surjective.

## Proofs

The Library's kernel-pair square `KernelPair.isPullback_scheme q` says that
`G ×_S ker q`, with the first projection and the action map
`(g, h) ↦ g h`, is the fibre product `G ×_Q G` of `q` with itself. The
restriction of `q` over `U` is the pullback of `q` along `U.ι = s ≫ q`
(Mathlib's `isPullback_morphismRestrict`); pasting it with the kernel-pair
square (`IsPullback.of_right'`) shows that `q ∣_ U` is the pullback of the
first projection along `s`. The first projection is the base change of the
smooth morphism `ker q ⟶ S` along `G ⟶ S`, hence smooth, so each `q ∣_ U` is
smooth (`MorphismProperty.of_isPullback`), and smoothness of `q` follows
because the opens `U` cover `Q` and smoothness is local on the target
(`IsZariskiLocalAtTarget.of_iSup_eq_top`).

For `surjective_of_local_sections`, the point `⟨a, ha⟩` of `U` maps under
`s` to a preimage of `a`.

The option `backward.isDefEq.respectTransparency false` on
`smooth_of_local_sections` lets Lean find the instance
`IsZariskiLocalAtTarget @Smooth`.
