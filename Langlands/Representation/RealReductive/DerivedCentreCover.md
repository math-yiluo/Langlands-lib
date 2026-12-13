# The finite central cover and Haar normalization

`finiteCentralCover_derivedCentreMultiplication` combines surjectivity
and the finite central kernel from `DerivedCentreSurjection` with the
open mapping theorem for topological groups. Both factors are locally
compact and second countable by `DerivedReductive`. Their product is
σ-compact, and the target is locally compact Hausdorff. The resulting
quotient map is a covering since its kernel is discrete.

Suppose the centre is compact. A continuous real multiplicative character
is trivial on the commutator subgroup. The logarithm of its absolute value
on the centre attains a maximum, which cannot be positive since squaring
doubles the value. Inversion then forces every value to vanish. Generation
by the two factors gives `zeroGroup_eq_top_of_compact_center`. Since the
group is connected it is of inner type. The split exponential test from
`ZeroGroupLieAlgebra` shows that the split Lie component is zero, and
`ZeroGroupCentre` puts the centre inside the maximal compact. These
norm-one and split results also apply to the derived group by finiteness
of its centre. The derived maximal compact is the intersection with the
ambient maximal compact, by the common involution. Consequently a product
belongs to the maximal compact exactly when its derived factor does.

`derivedCentreSliceHom` expresses the multiplication on the norm-one
subgroups. It remains surjective, open by the same open mapping theorem,
and proper by finiteness of the kernel. Take arbitrary Haar measure on
the derived norm-one subgroup and Haar probability on the central factor.
Their product pushes forward to Haar measure by properness and
surjectivity. Haar uniqueness gives the positive scalar taking this
measure to the prescribed measure, and scaling just the derived factor
by that scalar proves `haar_product_derivedCentreSliceHom`.

This gives the topological and measure comparisons for the compact-centre
reduction in Borel–Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, second edition (2000), II.5.1
and proof of II.5.4, printed pp. 40–41.
