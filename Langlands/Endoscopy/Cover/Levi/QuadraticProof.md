# The rational Levi criterion for the multiplication torus

`QuadraticLevi.geometry` proves the [quadratic geometry statement](Quadratic.md).
The proof of the two field assertions uses the same characterization of Levi
factors by split components, `leviCentralizerCharacterization`.

* In `isLeviOverBase_of_split_maximal` take the split maximal torus itself.
  By `maximalTorusCentralizer` its inclusion represents its centralizer.
  The identity of the torus is central. Any larger central split subtorus
  would, by composition, enlarge the original maximal torus. This proves
  the required maximality of the split component.
* In `surjective_of_anisotropic_levi` the split component given by the
  criterion has only the trivial homomorphism to the ambient group, by
  `IsAnisotropic.subsingleton_hom_of_isSplitSubtorus`. Every point thus
  commutes with the component after every refinement of the test scheme.
  The centralizer representation puts all rational points in the Levi.

`schemeEmbed_not_surjective` contradicts the second conclusion in SL₂.
The lower transvection has upper-right entry zero. An image matrix with
that entry zero has lower-left entry zero as well, whereas the transvection
has lower-left entry one. By `EllipticSL2.scheme` the torus is anisotropic
and maximal, so it cannot be a rational Levi. The first result then excludes
splitting over the ground field too.

For $E=F[η]$, `split` uses `WeilGm.normOneSeparableEmbeddingIso` with the
identity embedding distinguished. Normality of the quadratic extension
supplies splitting of the minimal polynomials. Connected reductivity of
SL₂ ascends along this algebraic extension and `maximalTorusBaseChange`
preserves maximality. Applying the first result over $E$ gives the required
parabolic and factorization of the base-changed inclusion. The same witness,
together with closedness and connected reductivity over $F$, supplies
`IsTwistedLevi`.
