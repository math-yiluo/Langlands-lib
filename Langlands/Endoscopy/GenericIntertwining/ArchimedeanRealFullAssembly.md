# Real full orthogonal Levi parameters and the middle reflection

Consider a standard Levi with real general linear blocks and a residual
full even orthogonal factor, for the split or quasi-split nonsplit real
form. `RealLevi.fullReal_parameter_cases` takes an irreducible tempered
Hilbert representation in the full component chart. It uses the general
linear statement `TemperedGLParameterStatement` and the independent
real residual inputs `TemperedParameter.ExistenceStatement` and
`TemperedParameter.ReflectionStatement`.

* If the special orthogonal restriction is irreducible, it admits a
  bounded Levi parameter and its reflection.
* In the other case there are orthogonal complementary constituents
  exchanged by the component representative. One has a bounded Levi
  parameter and the other has its reflection.

`IsOuterPair` gives the relation on the actual cocycles. At each real
Weil element the second matrix is obtained from the first by
`evenAction false`, conjugation by the middle exchange. The two
matrices can represent the same class. The theorem does not assert
that the two representatives distinguish constituents or recover a
choice of extension to the full group.

## Construction and proof

This is the outer-orbit comparison for the Levi description of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical
groups*, §§1.7 and 2.5, using the full-dual equivalence of
`Real.TemperedParameter.StandardParameter`. The residual representative
`reflectSection` applies the dual outer involution to the connected
coordinate. It is a section since this involution commutes with the
Weil action. Its standard image is conjugate to the original image by
the standard matrix of the nonidentity component, including for the
nonsplit action. Thus the image is continuous with compact closure.
The proof derives semisimplicity from containment of all integral
powers in that compact set. The Deligne factor is trivial here.

`reflectResidual` packages the resulting bounded parameter. Its
full-dual equivalence uses the outer sign and identity connected
conjugator. `realEvenAssembly_reflect` moves the middle exchange
through the block embedding, so the general linear data stay fixed.
On representations `epsilonTwist_parameter` uses the identity isometry
over the involution of the special group, then full-dual equivalence.
`IsEvenLeviParameter.reflect_of_model` applies this argument to a given
block model and obtains residual temperedness from the target Levi.
Finally `levi_tempered_cases`, `onSubgroup_outer` and `part_outer`
supply the restriction cases and the required block models. This
argument also allows a residual plane.
