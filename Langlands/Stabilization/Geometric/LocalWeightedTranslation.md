# Central translation through the invariant recursion

This module supplies a criterion for the translation hypothesis of
`LocalWeightedCharacter` in the local formula (3.1) of Arthur,
*A stable trace formula III. Proof of the main theorems*, §3, pp. 27–29.
It uses the recursion of `Local.Weighted.InvariantInputs` and its finite
height dependence.

`Inclusion.TranslationTree` relates each proper Levi term in the
recursion to the invariant integral on that Levi. Each node specifies
the following data and laws.

* The leading distribution $J$ commutes with central translation on
  geometric arguments and compact test representatives.
* Each lower Levi has compatible central data and a recursive presentation
  whose invariant integral on compact classes is the restriction of
  the given lower functional.
* The regular orbital values of $\phi_R$ on a translated input agree
  with the translated regular orbital values on the original input.

The tree is inductive. A node without proper terms needs only the
leading translation law. The hypotheses do not assert that all systems
of invariant inputs admit such a presentation.

For each lower Levi, `pull_component` deduces the pullback formula for
a compact height component from the regular orbital values. It uses
separation on the compact invariant quotient and the formula for the
height of a left translate. `translate_finite` then extends translation
of functionals from compact to almost compact classes. Take the union
of one finite set of determining heights and the other set shifted back
by the central height. Use this union on one side and its translate on
the other. The compact sums recover both functional values by the
finite cutoff argument in `Local.Weighted.EquivariantProof`. Reindexing
by the height shift and using `pull_component` identifies the sums
after pullback.

`TranslationTree.recursion` inducts on this presentation, applying
`RecursionTranslation.translates` on compact classes at each child and
`translate_finite` to the lower term at the parent. This proves the
translation laws required by `Realizes.ordinary_character`. Independently,
`RecursionTranslation.trivial` proves those laws for a trivial Levi
central subgroup by identifying both pullbacks with the identity.
