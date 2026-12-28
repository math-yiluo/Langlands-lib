# Elliptic sets in two presentations

The elliptic sets of Arthur, *A stable trace formula I. General expansions*,
§7, enter the stable rearrangement in §10, pp. 139–140. For the change of
presentation of *A stable trace formula II. Global descent formulas*, §2,
pp. 18–22, the following comparison reduces transport of these sets on a
given allowed part to a question about ordinary global classes.

`BasisTransport.RationalClasses` asks that in each direction a globally
elliptic orbital class on that part be represented on the other side
with the corresponding ordinary basis index. `IsGlobalElliptic` includes
the existence of a rational representative bounded outside the place set.
This correspondence is assumed, including the boundedness condition.
It implies the ordinary elliptic membership equivalence directly from
the definition by images.

There are two possible witnesses to extended ellipticity.

* For a nonzero inverse entry, the support of the embedded row puts the
  ordinary witness in the same part. On that part pullback of the ordinary
  basis and transport of extended coordinates give equality of the two
  entries. The equivalence on ordinary indices transports the existential
  condition in both directions.
* For a proper pair, use the bijection of representatives with their
  stable labels on the common auxiliary settings. The solution equations
  identify lower ellipticity. The image comparison on allowed parts
  identifies the remaining predicate.

`extended_elliptic` combines the two arguments. `stableFibre` restricts
the coordinate equivalence using preservation of the stable kernel.
`select` recovers the target hypotheses of `EllipticTransport.Selection`
from source ellipticity and admissibility, the ordinary correspondence
and Weyl constancy on the target. It applies the admissibility comparison
to the canonical global quotient extensions by the two central tori.
These constructions use the elliptic transport data and a resolved
coefficient system in universe zero. They require no comparison of the
values of the invariant elliptic forms.
