# Extending a height projection from rational matches

The supplementary term of Arthur, *A stable trace formula III. Proof of
the main theorems*, §3, pp. 28–30, Proposition 3.1(b′), (3.2′), uses
auxiliary stable orbital functions with almost compact support. To use
source tests cut at the ambient height one needs a height projection
compatible with matching and with the specified central translations.
`TransferCentre.projection` derives such an `AuxiliaryProjection` from
the following local data.

* A `TransferCentre` supplies a base matching pair and compatible central
  translations. A `SourceCentre.Inclusion` identifies the source central
  points with their images in the ambient group.
* An auxiliary height \(H\), a source height \(D\), and continuous
  `TransferParameters` give the two spaces of semisimple parameters and
  a map \(n\) agreeing with the norm on rational matches.
* `SameHeight` requires that any two rational matching pairs with equal
  auxiliary chart heights have equal source Levi heights.

## Central orbits of heights

Write \(d(z)\) for the linear height of a central lift \(z\).
For each \(b\) choose an anchor \(a\) as a function of the set
\(\{b+d(z)\}\), and a lift carrying \(a\) back to \(b\). Use a matching
pair at \(a\) if one exists, and the fixed base pair otherwise.
`representative` translates the chosen pair by the lift. If \(b\) occurs
in any pair, translating that pair backwards shows that \(a\) occurs too.
Thus the representative has height \(b\) in this case.

`project` takes the source Levi height of this representative. It agrees
with the source height at every match by `SameHeight`. For any \(b\),
the representatives at \(b\) and \(b+d(z)\) use the same anchor and the
same initial pair. Their auxiliary heights therefore differ by \(d(z)\),
even on an orbit containing no match. Comparing the second representative
with the translate of the first gives the source height law by
`SameHeight`. The point identity of `SourceCentre.Inclusion` then gives
the required ambient height law, including the Levi origin.

## A compatible parameter map

Keep \(n(c)\) where its source height equals the projection of \(H(c)\).
Elsewhere take the source parameter of the representative at \(H(c)\).
The decision is locally constant since both heights are locally constant
and \(n\) is continuous. The replacement is also locally constant on its
domain. The resulting `transferParameters` is continuous and satisfies
`norm_height` everywhere. It agrees with \(n\) at every match by
`height_on_match`, hence on their parameter closure by Hausdorffness.
`occupiedLimits` passes the original occupied-limit hypothesis to this map
since every replacement is realized by a rational source point.

This construction can change the parameter map away from the closure of
matches. It supplies the compatibility required by `AuxiliaryProjection`.
It makes no assertion that an arbitrarily prescribed extension of the
geometric norm to unmatched parameters has this height law.
