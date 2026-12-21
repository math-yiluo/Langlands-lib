# Halved data and the folded representative

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.2, pp. 28–29, use the parameter on the indivisible
restriction and half that parameter on its double. `mwProduct` expresses
this prescription after grouping over the embeddings of root fields.
The coroot coordinate on a multipliable orbit is used once for the
indivisible root and once for its double. This uses the identification
of the norm coroot of the pair with the highest coroot in each
adjacent component. The grouped coordinates are inputs to `PinnedWord`.
It also requires the sign condition for the data at symmetric roots,
the expanded expressions, and the ambient representatives.

Write \(r\) for `mwProduct`, \(r_0\) for `special`, and \(x\) for the
type R3 change. In \(r_0\) the two parameters agree. `special_eq`
writes this as one product with exponent two exactly on the multipliable
orbits. Multiplying the doubled factors back by the coroot values at
two proves \(xr=r_0\). The word computation of `DiagramInversions`
gives \(n'=\mathrm{sc}(x)^{-1}n\). Combining these identities yields
\[
 \mathrm{sc}(r)n=\mathrm{sc}(r_0)n'.
\]
This is the cochain comparison of Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, Proposition
3.5.2(1), in the supplied coordinates.

`PinnedWord.coord` includes the factor \(g^{-1}\sigma(g)\).
`PinnedWord.shift_coord` keeps this factor and uses \(r_0\) with \(n\).
It describes the shifted pairing in `CorootSystem.absolute` of
`DiagramShift`, where the explicit root factor uses the division by two
in the doubled case.
