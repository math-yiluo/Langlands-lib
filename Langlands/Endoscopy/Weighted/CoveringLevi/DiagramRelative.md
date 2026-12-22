# The relative scalar for a covering Levi

The [root comparison for a covering Levi](../DiagramLeviRoots.md) requires every symmetric root to lift.
The [full root cover](../DiagramRelative.md) lifts every root.

Fix a root chart, a pinned ambient torus $t$, a Lie splitting $p$, a map
$j$ of the stabilizer into the ambient torus and a Weil representative $Z$.
`DiagramTransferRoots.relativeConstant` is the product of the leading
root constant, the type 3 correction and the inverse pairing of the
[relative cycle](../DiagramScalar.md) with $Z$. The relative cycle multiplies
$t$'s representative by the push of the **inverse** Lie splitting cocycle.
This sign uses a transporter acting on the left.

The calculation concerns Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, pp. 154–155. The group factor uses
Mœglin–Waldspurger I.6.3(13) without the discriminant. The correction
of §2 of Waldspurger's errata is retained when comparing the explicit
root products. `leviLieOrbit_scalar` applies the group regularity test to
get a nonzero linear product, identifies the [matched Lie base
value](DiagramLieFactor.md) and cancels its character in the absolute
scalar using the restriction of the dual pairing. The result equals
`relativeConstant` times the inverse first extension value and the
second extension value. On the normalizing cosets both values are one.
There is no Lie coordinate or refinement element in `relativeConstant`.
This is a calculation with the fixed chart and pinnings. It does not
compare different tori.
