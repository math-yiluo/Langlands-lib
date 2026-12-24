# Determining the Weyl coset from the action on the pinned torus

`pinnedNormalizerCosets` proves `PinnedNormalizerCosetsStatement`. This is
the normalizer calculation used to compare choices of conjugating elements
as in Langlands and Shelstad, *On the definition of transfer factors* (1987),
§2.3 and Lemma 2.3.A. The calculation works for any family `n` inducing the
prescribed Weyl actions.

First, equality on rational points of the conjugation by `g` and the given
torus map implies equality of morphisms. Here `IsSplitTorus.hom_ext_kpoints`
uses the infinitude of the field and affineness of the target. Thus `g` gives
an element `m` of the normalizer. The image description in `weylGroup`
provides a Weyl element `w` with the same action as `m`. Consequently
`n(w)⁻¹ m` acts trivially on characters. By `weylAction_eq_one_iff` this
places its point in the centralizer. By `maximalTorusCentralizer` this point
is the image of a torus point `t`, giving the desired factorization of `g`.

For uniqueness, lift an equality of two factorizations to the normalizer and
apply the Weyl action. Both torus factors belong to the centralizer and have
trivial action. The remaining weight actions identify the two Weyl elements
by `RootPairing.Equiv.weightHom_injective`.
