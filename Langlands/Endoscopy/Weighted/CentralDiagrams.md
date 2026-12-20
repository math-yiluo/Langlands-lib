# Central translation in matching diagrams

In the shift argument of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.4.8, p. 309, the two Levi points
move together. `Unramified.DiagramAtlas` gives conditions on torus
coordinates under which the shift preserves each rational diagram and
the full Levi-regular locus. Both conclusions concern the Levi matching
before restriction to ambient regular elements.

## The equation in one chart

Use a field \(K\), intended to be an algebraic closure of the local field.
The two group schemes have twists \(\theta,\theta'\). A `DiagramSide`
specifies a Borel pair and an origin \(e\) in twisted coordinates whose
adjoint action preserves that pair. `fixed_at` shows that the same pair
works at \(te\). Indeed the torus maps into the Borel, and the additional
inner automorphism restricts by conjugation on each subgroup.

`DiagramCoordinates` supplies the two sides and a torus homomorphism
\(\xi:T\to T'\). With the inclusions into the groups understood,
`Pair` is the equation
\[
   y=te,\qquad \delta=\xi(t)e'
   \qquad\text{for some } t\in T(K).
\]
This is the coordinate description from I.1.3(1), p. 5, and
I.1.10(1)–(6), pp. 13–14. In that application the source origin comes
from a pinning and the target origin is its image. The choices of
origins and the endoscopic torus map are inputs here.

`Matches z w` means that some \(a\in T(K)\) maps to \(z\) and to
\(w\) under the two homomorphisms. Then `pair_mul_iff` transports the
equation by \(t\mapsto at\), with inverse \(t\mapsto a^{-1}t\). For a
central shift one uses the common restriction of the torus maps on
the center, as in I.1.7(1), pp. 10–11. Agreement at the chosen point
is required in each chart.

## Regularity and the two families of diagrams

For \(z\) in `schemeCenterPoints`, conjugation by \(z\) is the identity
on points over every test scheme. Hence `adjointAt_mul` identifies the
twisted adjoint automorphisms at \(zy\) and \(y\). This preserves
semisimplicity and allows `regular_mul_iff` to reuse the same smooth
affine model of the full centralizer, with its commutativity and its
neutral torus, as in I.1.3, p. 5.

In I.1.8, pp. 11–12, regularity is tested on the corresponding
**geometric** class, which can lack a representative over the local
field. Accordingly `RegularImage` requires a pair in the geometric
family and a `RegularModel` at every source point paired there.
`regularImage_mul_iff` translates a witness forward and pulls every
pair back by the inverse shift. This proves the equivalence even when
no rational diagram occurs.

`DiagramAtlas` assumes point maps into the two geometric charts and a
family presenting the regular locus of `LeviMatching.allRows` by this
geometric test. A separate map selects the coordinates for each rational
diagram label. The atlas requires the matching predicate at that label
to be the torus equation together with source strong regularity.
Completeness of the geometric presentation, the choices satisfying the
rationality conditions of I.1.10, and these identifications are supplied
by the atlas.

`Compatible` requires the point maps to carry the two left translations
to multiplication by \(z,w\), with \(z\) scheme-theoretically central
and `Matches z w` in every chart. `diagrams` then gives the equivalence
for each fixed rational label. `regular_iff` gives the equivalence for
regular membership of indices whose representatives are related by
the target translation. Given an orbital translation with the indicated
representatives and factor one, `target` restricts that law to regular
indices and proves that their images are regular.
