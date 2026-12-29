# Global extension orbits and their coefficients

The orbit step in Arthur, *On the transfer of distributions. Weighted
orbital integrals*, (9.14) and the proof of Lemma 9.2, pp. 91–94,
also appears in the global regrouping of *A stable trace formula I*,
Lemma 10.2, pp. 133–134. Here the matrix calculation allows the global
datum of `Endoscopy.Data.Localization`. Its conjugation cocycle need
only be cohomologous to the trivial cocycle after restriction to each
local Weil group.

## Marks and actions

Use the common Weil group of `ArithmeticRow.ambientL` and the Levi,
with the localizations of the Levi. The inclusion embeds the Levi
endoscopic subgroup and maps the dual Levi into the ambient dual group.
Its `mark` uses the image of the semisimple element modulo the product
of the ambient centre and the image of the connected fixed endoscopic
Levi centre. For an ambient datum `ambientMark` takes the coset modulo
the ambient centre alone.

`IsExtension` imposes ellipticity, containment of the ambient coset
in the Levi coset, and generation of the ambient endoscopic subgroup
as the product of its dual group and the embedded Levi endoscopic
subgroup. `Extension` consists of the marks so realized. In particular,
two realizations with identical subgroup and coset give one index.
`Enumeration.lookup` identifies a complete list without repeated marks
with this subtype.

`Actions` assumes the position bijections for the finite actions, the
surjections from the stabilizer of the Levi mark with the indicated
inner kernel, and compatibility with conjugation. The marked points
must cover the extensions up to such conjugation and be pairwise
inequivalent. `classify` chooses a representative by coverage.
If $y$ and $x$ take two marked points to the same mark, $x^{-1}y$
takes the first point to the second. Separation gives `class_iff`.
Transport and surjectivity give `orbit`, identifying the finite orbit
with exactly the positions classified by the marked point.

## The centre ratio

`ExtensionMark.order` is the relative index of the fixed ambient
centre in the fixed centre computed from the subgroup. Conjugation by
an ambient dual element preserves the former and carries the latter
to the fixed centre of the conjugate. `order_move` follows by mapping
both subgroups under the same automorphism.

For a principal position `IdentifiesCentre` requires the full subgroup.
For a proper position it requires an isomorphism of fixed centres
preserving the ambient subgroups. `GlobalWeights.order_eq` identifies
the resulting order with the centre entry of the transfer orders.
Finally `Actions.coefficient` applies `order_move` to the conjugator
from `class_iff` and unfolds `iLevi` at an elliptic extension. The
numerator is the Levi order and the denominator is the order at the
marked representative. No global coboundary is used.
