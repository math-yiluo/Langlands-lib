# Sections on affinoid tests

## Setting

`X`, `Y`, `Z` are objects of `SpaceOverField.{u, v}`: a complete
ultrametric field in universe `u` together with an object of the
analytic localization over it. Arrows of `SpaceOverField` may change the
field. A `TopChartPresentation` over a field is an affinoid atlas
presentation with a chosen chart whose range contains the range of
every chart; `overField` is its object of `SpaceOverField`, and
`topAlgebra` is the full affinoid algebra of the greatest chart. For
an arrow `f` between two such objects, `fieldChangingPullback` of
`FieldChangingTopChartPullbacks` is the bounded ring map between the
greatest-chart algebras.

## Tests and sections

An `AffinoidTest X` consists of a complete ultrametric field
`groundField` in universe `u`, a greatest-chart presentation over it
with chart-index and point universes `max u v`, and an arrow `map`
from its object of `SpaceOverField` to `X`. The source field may differ
from the field of `X`. The map is an arbitrary arrow; it is not
required to be an affinoid domain embedding. For tests `P` and `Q`,
`AffinoidTest.Hom P Q` is the type of arrows `f` between the sources
with `f ≫ Q.map = P.map`.

`affinoidTestSectionSubring X` is the subring of the product of the
rings `P.presentation.topAlgebra` over all tests `P` of `X` consisting
of the families `s` such that, for all tests `P`, `Q` and every
`f : P.Hom Q`, the pullback of `s Q` along `f` equals `s P`. The ring
operations are pointwise. `AffinoidTestSections X` is this subring as
a ring. Because the tests range over all fields and presentations in
the given universes, the ring lies one universe above them.

`eval P` is the ring map from sections to `P.presentation.topAlgebra`
taking the value at `P`, and `eval_comp` restates compatibility.

## Pullback

For an arrow `f : X ⟶ Y`, `pullback f` is the ring map
`AffinoidTestSections Y → AffinoidTestSections X` whose value on a test
`P` of `X` is the value of the given section on the test of `Y` with
the same source and map `P.map ≫ f`; this is `eval_pullback`.
`pullback_id` and `pullback_comp` prove that `pullback (𝟙 X)` is the
identity and that `pullback (f ≫ g)` is `pullback g` followed by
`pullback f`.

## Greatest-chart spaces

Let `P` be a greatest-chart presentation over a field `K`, with
universes as above. `ofTopAlgebra P` is the ring map from `P.topAlgebra`
to `AffinoidTestSections P.overField` that sends an element to the
family of its bounded pullbacks along the maps of all tests;
compatibility follows from `fieldChangingPullback_comp`.
`pullback_ofTopAlgebra` proves, for a greatest-chart presentation `Q`
over a field `L` and an arrow `f : Q.overField ⟶ P.overField`, that the
pullback along `f` of the section of `b` is the section of the bounded
pullback of `b`.

`topAlgebraEquiv P` is the ring isomorphism
`AffinoidTestSections P.overField ≃ P.topAlgebra` given by evaluation
on the identity test, with inverse `ofTopAlgebra P`. One composite is
the identity by compatibility along each test map, viewed as a map of
tests to the identity test, and the other by
`fieldChangingPullback_id`. The isomorphism is with the whole algebra,
which may have nilpotent elements; no reducedness is assumed.

## Scope

The module defines the ring of compatible families and computes it on
greatest-chart spaces. For a general `X` it proves nothing about the
relation of this ring to the structural sheaf of `X`, and it gives the
ring no norm or topology. The maps are ring maps; linearity over a
ground field is not stated.

## Source

The definition is derived. It uses the affinoid function algebras
underlying the structural sheaf of V. G. Berkovich, *Étale cohomology
for non-Archimedean analytic spaces* (1993), §1.3, printed p. 25
(PDF p. 22), and the morphisms between analytic spaces over varying
fields of §1.4, printed p. 30 (PDF p. 27). Berkovich does not define
sections by families on test spaces.
