# Central sections in a specified regular frame

`RegularTorusChart.sheetCentre` specializes the
[disc centre property](../DiscCentreChart.md) to a regular frame over
$\operatorname{Spec} F$. Let $b$ map the disc to the parameterized curve,
and let $a$ be the parameter. The pullback equation for the family and the
condition on $b$ show that the composite $a\circ b$ lies over the required
base point. [Extending the outer coordinate](OuterDisc.md) gives a lift
of the disc whose restriction agrees with the frame. Only the outer
coordinate needs this extension.

The disc property applies to the direct pullback $(a\circ b)^*J$. The disc
model of the specialized centralizer is the iterated pullback $b^*a^*J$.
The isomorphism `pullbackComparison` goes from the iterated pullback to the
direct one. Smoothness and affineness pass to the direct pullback along
its inverse. Apply `HasDiscCentre` once and transport the resulting family
through that inverse.

* `sheet_surjective_of_iso` uses `rationalComponentEquiv` on the special
  fibre. To hit a component, take a section over its inverse image under
  this equivalence. Naturality of `baseChangeSectionHom` identifies the
  reduction of the transported section with the desired class.
* `sheetOverArc` regards the field test as a morphism over the coefficient
  scheme by composing the base maps with $a$. The equality
  `sheet_section_comparison` identifies the chart input of the transported
  section with the restriction of the original section along this morphism.
  It follows by projecting to $J$ and using `pullbackComparison_inv_fst`.

The test is affine, so `CentreAt` computes every lattice value in the
original frame. The [constant calculation](Constants.md) converts those
values into the underlying character of `tameCentre` for each member of
the transported family.
