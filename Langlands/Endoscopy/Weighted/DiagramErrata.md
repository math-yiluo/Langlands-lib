# Type 3 correction of the absolute factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
I.2.2, pp. 28–29, use halved data on the double in the geometric
cochain. Their explicit term on p. 33 in case (c) has argument
\(N\alpha(\nu)+1\). For that choice of geometric cochain,
`correctedAbsolute` applies the division by two of Waldspurger,
*Errata*, §2, to the explicit term. The formula uses the inverse
pairing of I.6.3 and omits the discriminant.

Write \(C\) for the product of the character values at two on case (c)
rows. `correctedAbsolute_eq` rewrites the quotient of `mwAbsolute` by
\(C\) as the corrected explicit product times the original extensions
and inverse pairing. Since the absolute factor on a regular matching
torus is a unit, equality with the original product is equivalent to
\(C=1\). If only one doubled row can contribute, this tests its
character at two. If each character is unramified in the valuation
description of `RootFactor` and two has valuation zero in each field,
the two absolute products agree. This covers the sign check on the
unramified normalizing tori in I.6.3(13).

## Counting the signs

For a diagram with a coroot system, a dual cycle and extensions of the
norm characters, `correction_parity` computes \(C=(-1)^m\). The number
\(m\) counts symmetric rows with nontrivial dual norm where the
type 3 ratio fails to be a relative norm. This ratio is two on a
multipliable row and one elsewhere. The proof evaluates each row
by `pair_two`. The character of the fixed field squares to one on the
ratio because its square is a relative norm. The character kernel
therefore determines the sign. Asymmetric rows contribute one.

## Using the ambient pinned lift

`shifted_absolute` implements the alternative in Kottwitz–Shelstad,
*On splitting invariants and sign conventions in endoscopic transfer*,
Proposition 3.5.2. Keep the explicit term of I.2.2 and shift the pinned
cochain by the type 3 inversion product. For a `PinnedWord`,
`shift_r` in `DiagramPinnedWord` gives the special data in that
cochain with the ambient lift. The inverse pairing changes by \(C\),
which equals \(C^{-1}\). Thus the result is `correctedAbsolute`
with the original cochain.

For the comparison in Waldspurger §5.4, `shifted_relative` uses the same
shift in `relativeConstant`. The sign already present there cancels
the change of pairing. What remains is the corrected leading product
times the inverse pairing on the original relative cycle. In contrast,
`CorootSystem.relative` in `DiagramShift` starts with the original
absolute normalization and moves its sign into the pairing. Neither
calculation assumes that \(C\) is constant across tori.
