# Lie comparison over a common Levi

In the descent of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.4, pp. 153–155, one compares representatives in several
ambient centralizers. The following construction isolates a sufficient
geometric condition for this comparison. It assumes two maps out of a
common group over a field and an isomorphism of the ambient groups after
field extension that intertwines the maps.

`LeviPreimage.extension` uses the identity on the common group after
base change. `LeviPreimage.comparison` identifies the Lie algebras with
coefficients in the extension field by composing base change with the
Lie coordinates of this extension. `comparison_apply` proves that it
carries the first image of a common vector to the second.

* `Aligned.discriminant` compares discriminants by scalar extension and
  invariance under Lie equivalence. Injectivity of the field map gives
  equality in the ground field.
* `Aligned.central` uses surjectivity of the comparison to transport
  vanishing of every bracket over the extension field. Injectivity of
  scalar extension then gives the rational bracket identity.
* `Aligned.regular` assumes the first ambient group is connected
  reductive. The maximal torus representing the first centralizer stays
  maximal after extension. The ambient isomorphism carries this torus to
  the second centralizer. A closed representative of that centralizer
  over the ground field becomes isomorphic to the transported torus.
  Commutativity descends by faithful flatness, and the maximal torus
  criterion under base change applies to the resulting commutative
  group scheme. The discriminant comparison supplies nonvanishing.

These arguments do not require a rational isomorphism of the ambient groups.
