# Descending the affine Springer condition

`Langlands.Ngo.Counting.springerOrbitTransport` proves
`SpringerOrbitTransportStatement`, the compatibility of the integral
condition of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.2,
with the coefficient action used in the proof of Lemma 8.2.6, p. 144.

First, `ExtendsTranslate.pull` pulls a witness back along a commutative
square of punctures. Naturality of the action transports the equation on
the puncture. The reference section stays the same because the morphism to
the terminal object over the base is unique. For a square of isomorphisms
one may also pull back along the inverse square.

Apply the adjunction between composition and pullback twice to the section
on the power series disc. The two evaluations commute with restriction to
the puncture. On the reference section, `SpringerDatum.point_specialize`
and the second adjunction recover the original section pulled back to the
puncture. On a translate the two action identities `point_smul` give the
action of the group point projected through both pullbacks. The composite
adjunction gives a bijection on extending sections, so the test is an
equivalence. Change discs using \(b\) and the identity on the puncture.
By multiplicativity of `rationalLoopEquiv` and `loopProjection`, the
projected inverse loop is exactly the specified point of the original model.

Finally restrict the coefficient automorphism to the intermediate ring by
lifting the images of its elements. Injectivity of the fraction field map
proves the ring laws, and compatibility of the two scalar towers proves
that this restriction fixes the original base. The resulting commutative
square pulls back an extending section to one for the conjugate, by the
second identity of `loopProjection`. Apply the same argument to the inverse
automorphism and cancel the two puncture maps for the converse.
