# Classical pullback of associated sections along an étale map

Let `f : Y ⟶ X` be an étale morphism of complex schemes locally of finite type, and let
`t` be an étale transport datum along `f.left` from a finite geometric torsor `V` with
coefficients `M` on `X` to a finite geometric torsor `V'` with coefficients `M'` on `Y`.
For an open `O` of the complex points of `X` and a section `s` of the classical inverse
image of the associated sheaf of `(V, M)` over `O`, take the ordinary pullback of `s` to
the preimage of `O`, apply the classical étale pullback comparison
`classicalEtalePullbackIso`, and then the classical image of the étale transport map of
`t` (preceded by the identification of étale inverse image with restriction). The theorem
`classicalEtalePullback_associated_value` evaluates the resulting section, viewed as an
associated section on the site of local homeomorphisms over the complex points of `Y`. At a
point `y` of the product of the target cover with the preimage of `O`, its value is the
coefficient morphism of `t` applied to the value of `s` at a point `y'` of the product of
the source cover with `O`. The points are linked through a point `x` of the common cover
of `t`. The first coordinate of `y` must be the image of `x` under the target map, and the
first coordinate of `y'` must be the image of `x` under the complex-point map
`classicalTransportSourceOver` of the scheme morphism from the common cover to the source
cover. Because the second factors are opens, a point of each product is determined by its
first coordinate.

The proof first works on a classical chart, given by an étale object `U` over `X`:

- `classicalChartTransportSection` is the composite of ordinary pullback to the
  preimage of the open, the ordinary restriction comparison, the restriction comparison
  of classical inverse images, and the classical image of the transport map.
- `classicalAssociatedTransportMap_openRestriction` identifies this composite, after the
  unit of the sheaf equivalence and the associated-section comparison, with the
  restriction of the original section followed by the classical transport map of the
  chart. It is proved by naturality of the comparison isomorphisms, the formula for the
  ordinary pullback of a section through the local-homeomorphism restriction, and the
  triangle identity of the sheaf equivalence.
- `classicalChartTransportSection_value` evaluates both sides with the pointwise formula
  for classical transport on the common cover and the restriction formula for associated
  section functions.
- `classicalEtalePullbackChart_section` shows that the classical étale pullback
  comparison for the structure map of the chart, followed by the transport, is the chart
  composite. Both unfold to the same comparison isomorphisms after cancelling the
  identification of inverse image with restriction.
- `classicalTransportSourceOnCover_left` identifies the chart source map on complex
  points with `classicalTransportSourceOver`. `classicalEtalePullbackChart_value` then
  builds the common-cover point from `x` through the identification of a product with an
  open as an open preimage.

For a general `f`, the target object is written as an object over `X` and `f` as the
structure map of the étale object `f.left`. The general theorem is then the chart
statement for that object.
