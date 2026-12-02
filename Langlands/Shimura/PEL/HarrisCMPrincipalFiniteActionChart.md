# Finiteness of compatible clopen loci on ordinary Harris action charts

Start with an ordinary polarized datum of the Harris dimension over a
noetherian affine scheme over the CM field. A relative endomorphism
representation with graph polynomial pieces supplies the joint action
scheme. The existing `GeometricMarkingCompatible` condition tests its
classified integral action and the pulled-back ordered marking by the
normalized Harris frame lifting condition over the test field.

`clopenChart` is the actual open subscheme for a specified clopen subset
of the joint action scheme. If every geometric point of this clopen
has compatible marking, `isFinite_clopenChart` proves its structure map
to the ordinary affine chart is finite in the division case.
The proof chooses the uniform graph polynomial of every order basis
element. The calculation at a field-valued test first obtains characteristic
zero from its map to the base CM field. The geometric marking condition
supplies the full level premise of the section-rank formula for the
classified action. Each basis element is nonzero, so the formula gives its
rank at every positive exponent and hence eventually at `atTop`. The
graph-piece criterion applies these eventual equalities to factor the
clopen inclusion through the finite joint scheme with the chosen labels.
Because the original clopen inclusion is also a closed immersion and the
bounded inclusion is a monomorphism, the factorizing map is a closed
immersion. Finiteness follows by composition.

The finiteness calculation uses finite étale torsion, the uniform
positive square index of the quadrupled primitive polarization and an
isomorphism from the embedding module to the ordinary cubic.
`markingChart` applies `clopenChart` to the compatible marking locus.
With duality base-change naturality and a compact open level equal to
the congruence subgroup at the marking modulus, the geometric membership
comparison gives compatibility at every geometric point of this chart.
This proves `isFinite_compatibleMarkingLocus` under the finiteness
hypotheses above. With the same duality naturality, torsion and level
inputs, `markingChartIso` gives the natural classification on all
locally noetherian tests by the marked action functor.
