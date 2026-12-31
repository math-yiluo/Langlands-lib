# Transfer and changes of p-adic splitting field

Fix a p-adic field $F$ and an algebraic closure $\Omega$. For a finite
subextension $E/F$, `padicGeometricUnits` is the composite of
[geometric reciprocity](NonarchReciprocity.md) on $W_E$ with the
inclusion $E^\times\hookrightarrow\Omega^\times$.

For $E\subseteq L$ finite over $F$, `padicGeometricUnits_transfer`
computes the transfer of this homomorphism from $W_L$ to $W_E$. It is
`padicGeometricUnits` for $E$. The subgroups may be presented by equal
subgroups $H=W_E$ and $U=W_L$ inside $H$, and the input homomorphism
is specified by its values. After substituting these equalities, the
homomorphism on $U$ factors through the projection to the topological
abelianization of $U$. Postcomposition commutes with transfer, leaving
the [abelianized transfer](../../ClassFieldTheory/Local/Transfer.md).
Now apply the transfer square for the [constructed normalized
family](../../ClassFieldTheory/Local/CommonClosureExistenceGeometricReduction.md)
using the [geometric cup comparison](../../ClassFieldTheory/Local/FiniteGeometricCupArtinComparisonProof.md).
The two inclusions of $E^\times$ into $\Omega^\times$ agree by construction.

Suppose both fields are Galois over $F$ and split the affine commutative
group scheme $T$ as a torus. `padic_matches_tower` proves equality of two
abstract characters of $T(F)$ matched to the same ordinary cocycle at
these two fields with arbitrary sections and the respective p-adic
coefficient maps. Restriction from $L$ to $E$ composes with the larger
Weil quotient to give the smaller one. The kernel of the inner quotient
is $W_L$ inside $W_E$ by the [kernel identifications](PadicOrdinary.md).
Hence the preceding transfer computation supplies exactly the hypothesis
of the [tower comparison](GeometricFactorTower.md).
