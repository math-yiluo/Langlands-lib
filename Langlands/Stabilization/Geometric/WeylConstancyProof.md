# Comparison of the Weyl polynomials over a stable semisimple part

`weylConstancy` proves `WeylConstancyStatement`, a geometric input to
localizing the admissibility condition of Arthur's *A stable trace
formula I. General expansions*, §1, in the setting of Lemma 7.2. Its two
conjuncts are `MultipleGroup.GeometricallyConjugate.weylPolynomial_eq` and
`GlobalCentralTorus.Character.weylConstant`.

## Comparison by a frame

`MultipleGroup.GeometricallyConjugate.weylPolynomial_eq` treats the
first conjunct. Geometric conjugacy quantifies over all frames of the
multiple group, so it suffices to choose one frame in the nonempty frame
class. Its isomorphism from component \(j\) to component \(i\) over
\(\bar k\) gives a group scheme isomorphism `toBaseChangeIso` of the two
base changes. The point equivalence `coverPointsEquiv` at the identity of
the cover sends a scalar extension of a rational point to the composite
with the structure map. This follows by projecting to the original
scheme, using `rationalExtend_fst`. Under the same equivalence,
`toBaseChangeIso_coverPoints` identifies the action of the group scheme
isomorphism with the given action of the frame.

Thus, on the base change of component \(i\), the extension of \(x\) is
conjugate to the image of the extension of \(y\). This group is connected
reductive over \(\bar k\). Apply `weylPolynomial_conj` there, then use
`weylPolynomial_localize` twice, with the identity isomorphism for
\(x\) and the frame isomorphism for \(y\). Injectivity of scalar
extension on polynomials gives equality over \(k\).

## Comparison on the locus

`GlobalCentralTorus.Character.weylConstant` treats the second conjunct.
Two points of an ordinary semisimple class have equal tuples by
`weylTuple_of_mem_orbit`. Next let one ordinary class belong to the
stable part defined by another class. By definition of the stable part,
there are lifts of the two classes that are geometrically conjugate at
every place. The first comparison identifies their local polynomials,
hence their tuples after transport to the completions. So every point of
a class in the stable part defined by a class \(r\) has the tuple of the
points of \(r\).

Let the stable part be defined by the class \(r\), and let \(s\) be a
class in it. For a point in the locus take the orbit representative and
its semisimple lift supplied by `HasSemisimpleClass`. The lift belongs to
a class \(t\) in the same part. The preceding paragraph compares both
\(s\) and \(t\) to \(r\). At each place
`Component.weylPolynomial_semisimplePart` removes the unipotent factor,
and orbit invariance passes back to the original point of the locus.
