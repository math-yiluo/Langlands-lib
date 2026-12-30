# Lifting points of a scheme presentation

Let `F` be a category-valued pseudofunctor on schemes over `B`, with
objects `ξ` over `U` and `η` over `T`. A point of their point fibre on
`b : S → T` consists of a map `a : S → U` over `B` and an isomorphism
between the two restrictions. The lemmas in `PresentationFiber` express
the affine square-zero criterion for smoothness in terms of these data.

`rep` transports a representation by a scheme `V` over the underlying
scheme of `T` to the iterated slice over `T` in schemes over `B`. The
universal point corresponds to the identity of the representing object.
The first component of this point gives a projection to `U`. Naturality
of the representing bijection proves `factor`, which factors `a` through
that projection.

For `q : S₀ → S` and `R` over `S`, `Lifts` asks to lift a map `a₀` from
`S₀` to `U` together with an isomorphism from `a₀*ξ` to `q*R`. The
isomorphism in the lift must recover the given one after restriction
and the pseudofunctor's composition comparison `compIso`.

* `lifts_of_presentation` assumes a smooth surjective scheme presentation
  and takes `q` to be the spectrum of a square-zero quotient. Represent
  the fibre against `R`, lift the corresponding map by smoothness, and
  evaluate the resulting point over the identity of `S`. The identity
  comparison identifies the second component with an isomorphism to `R`.
  The restriction formula for `identityPoint` recovers the specified
  isomorphism on `S₀`.
* `smooth_of_lifts` assumes these lifts exist for all such quotients and
  all `R`. For a lifting square over `T` take `R = b*η`, where `b` is
  the bottom map. The composition comparison for `b` and `q` converts
  the lifting hypothesis into surjectivity of restriction on fibre
  points. Transport the lifted point back across the representing
  bijection. With local finite presentation this proves smoothness of
  `V → T` by `HasAffineSquareZeroLifting.smooth`.
