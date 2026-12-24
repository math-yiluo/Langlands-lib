# Local support bounds for products on the Levi height domain

Arthur, *A stable trace formula III*, pp. 39–40, (3.10)–(3.12′), uses
products in which a single local factor is allowed almost compact support.
`LeviProductBounds` specifies sufficient support hypotheses for such a
product on a global Levi $M$ of $G$, with compatible central tori $W,Z$.
The hypotheses concern the chosen representatives of the local factors.

For $w\in V$, `pullFactor` evaluates a local representative at the
$w$-coordinate of a point of the central height domain. `componentFactor`
restricts the representative to the localization of a given component
$i$ of $M$. For each $i$, the distinguished place $v$ must belong to
`splittingCoordinates` for that component, as in the rank condition on
pp. 23–25. At $v$ we impose `SupportBoundsAt`, which requires compact
containment modulo the local centre on each full height fibre and a
compact bound on the ambient heights after central translation within the
support. At $w\ne v$ the localized representative must have compact
support modulo the image of $W$.

`LeviProductBounds.supported` places the product on component $i$ in
`GlobalLeviEmbedding.SupportedProducts`. The exceptional subspaces are
the range of the local map at $v$ and zero at the other eligible places.
The ordinary subspaces are zero at $v$ and the corresponding ranges
elsewhere. The exceptional zero function satisfies the two bounds since
every eligible place is finite. Factoring out the $v$-coordinate now
expresses the product as a generator of `singlePlaceSpan`.

`LeviProductBounds.compactSupport` applies
`GlobalLeviEmbedding.compactSupportMod_of_supportedProducts` to the
product on the full disjoint union. Its restriction to the height domain
is the `domainProduct` of the pullbacks. This gives the `support` field
of `HeightDomainProducts` independently of any smoothness or compact
type conditions.
