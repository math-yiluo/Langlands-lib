# The twisted Weyl torsor and its division map

In §1.3.3 on printed p. 11 of *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), Ngô describes the Weyl torsor on the
regular semisimple open. The pullback along a section appears in §1.4
on p. 13 before (1.4.2).

For a twist `A` and a section `c` over a scheme `T`, `A.Lifts c` is the
type of lifts through `A.cover`. It describes sections of the pullback by
the universal property. The regularity condition is that the inverse
image of `A.regular` is all of `T`.

* `ToralTwist.locally_lifts` assumes the finiteness, surjectivity and
  étaleness on the regular open occurring in `ToralTwistCoverStatement`.
  The proof factors `c` through the regular open, pulls back the restricted
  cover and uses its second projection as a lift. Its first projection is
  the required finite étale surjection.
* `ToralTwistTorsorStatement` asserts `W.SimplyTransitive` for every twist
  and twisted Weyl action under the field and root hypotheses of
  `ToralTwistCoverStatement`. It asks for unique translation between
  lifts over **every** test scheme. In conjunction with local existence
  and invariance this is the Weyl torsor property for the étale topology.
* Given simple transitivity, `Weyl.division` chooses the unique element
  taking a first lift to a second. `orbitEquiv` identifies the group of
  sections with the set of lifts once one lift has been chosen.
  `division_mul` computes the translation from `x` to `z` as the product
  of the translation from `y` to `z` with that from `x` to `y`, in this
  order for the left action. The proof uses the action law and uniqueness.
  The same uniqueness applied to restriction gives `division_naturality`.
