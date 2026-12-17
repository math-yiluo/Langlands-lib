# Local closedness via the discriminant

The local closedness assertion in Goresky–Kottwitz–MacPherson,
*Codimensions of root valuation strata*, Theorem 8.2.2(1), p. 19,
is used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.7, pp. 102–103. This formulation uses specialization with the
discriminant order held fixed.

`StratumSpecializationStatement` concerns a quotient arc over a
valuation subring $R$ of a field $K$, with basic invariants extended
from the algebraically closed ground field. Suppose its generic arc
belongs to the stratum and the leading coefficient of its discriminant
is a unit of $R$. Then the arc obtained by applying any field-valued
ring map on $R$ belongs to the stratum with the same Weyl element and
root orders, using the image of the rotation scalar.

The reason for the unit condition is that it permits one to apply
`ToralOrbitIntegralStatement` to the ramified lift. In integral
coordinates, the twist equations and the identities on the invariants
survive specialization. Each root order can only increase. Their
sum stays fixed because the product of the root evaluations is the
expanded discriminant with unit leading coefficient.

`StratumClosedStatement` concerns a nonempty stratum with primitive
rotation and a level $N>2e$. It gives a locally closed realization
on jets and a stronger relative closedness assertion. Write $D$ for
the discriminant in the chosen generators. The jet image is closed in
the locus where $D$ has exact order $d$, with
$\operatorname{ord}(w)d=\sum_i m_i$ and $d<N$. Indeed, lifting a
valuation-ring jet with zero tail gives the unit condition above if
both of its fibres have order $d$. This is the specialization test
of `ValuativeClosedStatement` for the constructible jet image.
