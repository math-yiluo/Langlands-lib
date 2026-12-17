# Connected families and components of the point space

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §§4.3.1 and
4.10, uses geometric connected components of a Picard stack. The following
comparison is derived for presheaves with the chart data of `FamilyPoints`.
It applies to a presheaf of isomorphism classes once such an atlas is given.

Let $F$ be a presheaf on schemes over $B$. For $b\colon\operatorname{Spec}
\Omega\to B$ with $\Omega$ a field, `familyComponents F b` identifies two
sections if joined by a chain of connected families over $\Omega$. In one
step the two sections are restrictions of the same family along rational
sections of its connected parameter scheme over $\Omega$. Each family
maps continuously into `Points F` with `familyTopology F`. Hence
`toPointComponents F b` takes a class to a well-defined topological component.

Suppose $B=\operatorname{Spec} k$ with $k$ and $\Omega$ algebraically closed.
Let `A : FamilyAtlas F` have chart locally of finite type over $k$.
`FamilyAtlas.componentsEquiv` shows that the map above is a bijection.

* In a locally finite type scheme over $k$, each connected component is open
  and remains connected after base change to $\Omega$. Two $\Omega$-points
  in it therefore give equal classes by restricting to that component and
  pulling it back to $\Omega$. This is `familyClass_eq_of_component`.
* Choose a $k$-point of each component of the chart and extend it to
  $\Omega$. Label that component by the resulting class. For the smooth
  self-overlap cover, choose a point the same way in each of its components.
  Both projections give the same label by the overlap equation. The label is
  continuous with discrete target, so it descends to the point space and
  factors through its connected components.
* Every $\Omega$-section lifts to the chart by taking a rational point of its
  smooth surjective overlap over $\Omega$. This proves one inverse identity.
  For the other, every topological point comes from the chart, where the
  chosen point lies in the prescribed component.

`FamilyAtlas.changeField` goes through this common point space for any two
algebraically closed extensions of $k$. When there is a map of field spectra
between them over the base, `changeField_class` identifies the bijection
with pullback of sections.
