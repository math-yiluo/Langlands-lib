# Geometric coverage by the pinned disc product

`geometricProduct_essSurj` proves the object part of the geometric product
construction in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15,
p. 84. It concerns the gluing and twisting functor **before** taking the
diagonal quotient. It gives no conclusion about arrows of that quotient,
properness or the topology of the product map.

Use the split pinning in good characteristic, the twisted group and Lie
schemes, a Kostant pair and its regular centralizer data. The root datum
is reduced with finite free character and cocharacter lattices. The weight
identification intertwines the two actions of the finite outer group. Fix
a line bundle on a smooth separated curve over an algebraically closed
field and take an algebraically closed extension as test field. Choose
coordinates at a finite set of closed marks. The parameter must be regular
semisimple away from the marks, and a pair in its Higgs fiber is chosen as
reference. Every pair of this fiber is then isomorphic to the result of
gluing disc modifications of the reference and translating by a torsor
under the full pulled-back centralizer.

* `lineChart` starts with a scheme of outer frames. It constructs the
  cameral evaluation using `cameralDataOfComparison` with the given
  stabilizer comparison and extension. Regular evaluation, compatibility
  with scaling, and descent along line frames produce `cameralLineChart`
  for the same full group `lineGroup` used in the action.
* `lineCover_surjective` transfers good characteristic across the root
  datum identification. `toralTwistCover` gives surjectivity on the
  untwisted line coordinate. The line twist preserves it, as does restriction
  to the regular open by base change.
* `linePunctureSections` takes the finite étale scheme of outer frames from
  `finiteFrameCover`. Its surjectivity and the preceding two constructions
  give all the chart inputs of `geometricPunctureSections`. Thus every
  centralizer torsor on each puncture has a section.
* `geometricProduct_essSurj` applies `lineProductMap_essSurj` with this
  vanishing. No separate torus chart or puncture section is assumed.
