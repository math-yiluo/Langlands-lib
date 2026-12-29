# Central representatives after a change of base

`RegularTorusChart.hasDiscCentre_pullback` proves the second assertion of
[the disc chart statement](DiscCentreChart.md) for any regular torus chart
$H$ with smooth affine group $J$ and the disc property. The proof uses the
[definition of the pullback chart](TorusChartBaseChange.md) and the
[functoriality of rational components](../../GroupScheme/IdentityComponentRationalTransport.md).
It is independent of the line twist and the hypotheses of the arc formula.

Write $p:C\times_X X'\to C$ for the projection of coefficient spaces.
Let $b$ be a disc in the new coefficient space and $w$ a lift to the new
outer cover. `RegularTorusChart.centreAt_pullback` starts with a family of
sections for the projected pair. The inverse of `pullbackComparison`
identifies the group $(p\circ b)^*J$ of that family with $b^*p^*J$.
Transport each section along this isomorphism, keeping its index $\psi$.
Two compatibilities give the result.

* On the special fibre `rationalComponentEquiv` gives a bijection of
  rational component quotients. For a class in the target, choose a section
  meeting the inverse image class. By `baseChangeSectionHom_naturality`,
  reducing the transported section gives the image of its reduction. Thus
  the transported family still meets every class.
* On an affine test $i$ of $b$, the pulled back chart evaluates in the
  projected frame. The two projections of a transported section to $J$
  compose to the original projection by `pullbackComparison_inv_fst`.
  Consequently `section_overArc` identifies the point used for evaluation
  with the original section restricted to the same test over $p\circ b$.
  The projected outer frame is the restriction of the projected lift.
  The test map on underlying schemes is unchanged, so the character value
  is still the pullback of $\psi([m])$.

Finally let $q:X'\to X$ lie over $u:B'\to B$. For a geometric point
$s:\operatorname{Spec} k\to B'$, the projected disc lies over $u\circ s$
by commutativity of the square. The two pullback identities for the
coefficient space and outer cover give the required compatibility of the
projected lift. Applying the original disc property now supplies the family
used above. The square of $q$ and $u$ need only commute.
