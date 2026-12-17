# Gluing with one datum at each marked point

Fix a finite set $s$ of closed points of $X$ and coordinates as in
`FamilyDiscPatch`. For each commutative test algebra $R$,
`discAt` and `punctureAt` are the two spectra over $X_R$ for a
single mark $x$. They use the power series and Laurent series rings
over $k(x)\otimes_k R$. The arrow `punctureIn` is induced by the map
from power series to Laurent series. `puncture_square` checks that
this arrow agrees with the map on disjoint unions.

Given a map from the union of punctures to the complement, the objects
of `IndexedTorsors` have the following data.

* `left` is a torsor on the complement.
* `right x` is a torsor on `discAt` for each $x\in s$.
* `hom x` identifies the restriction of `left` to `punctureAt` with
  the restriction of `right x`.

`IndexedPairs` uses quotient objects on the pieces, so each identification
respects the equivariant maps. In each category a morphism consists of
isomorphisms on the pieces commuting with the puncture identifications.
These descriptions unpack `Coproduct.IndexedPatch` for the torsor and
quotient pseudofunctors.

For an affine group scheme on $X_R$, `splitTorsors` and `splitPairs`
identify the patch categories on the disjoint unions with the indexed
categories. The proof uses `TorsorPatchComma`, then
`Coproduct.splitEquivalence` with the two coproduct cocones and the
classifying or quotient stack theorem. Splitting needs no smoothness
assumption on the curve.

Now assume the field is perfect and $X$ is smooth of relative dimension
one and separated. Given `CartierDiagramStatement`, use its arrow
`intoAway`. For an affine flat group scheme locally of finite
presentation, `indexedTorsorGluing` is an equivalence from global
torsors to the indicated indexed category. For an affine target,
`indexedPairGluing` gives the corresponding equivalence for pairs.
These are the composites of the restriction equivalences in
`FamilyDiscGluing` with the two splitting equivalences. In particular
the inverse functors glue the individual data, including their arrows.
