# The Jacquet family for block induction on GL

The conventions come from AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7
(pp. 24–25) and §1.8 (p. 27). The product of the ambient longest permutation
and the Levi longest permutation reverses block order while preserving
order within each block. `long_eq` identifies the Tits lift used here with
the `BlockModels.weyl` representative of the reversal. The inverse of the
unsigned permutation matrix conjugates the opposite radical onto the upper
radical of the reversed block shape. The diagonal Tits signs lie in the Levi
and normalize the opposite radical. `mem_reverse` thus gives exactly the
domain $N'=\widetilde w_0\overline N\widetilde w_0^{-1}$.

`jacquetCell` uses the product of the supplied additive Haar measure in all
scalar entries of that radical. This is `conjugatedRadicalMeasure` with
identity conjugation and scale one. In applications the measure on the field
is self-dual for the chosen additive character. `JacquetCell.integrand` uses
$\omega(f(\widetilde w_0^{-1}n'))\chi(n')^{-1}$. The character here is the
entrywise character of the upper unipotent subgroup.

`JacquetFamily` asks for nonzero Whittaker functionals on all block twists,
with analytic values on flat sections of every affine complex line. On each
line with strictly decreasing real slopes it asks for `JacquetCell.Continues`
from an open set containing all sufficiently large positive real arguments.
The requirement on the initial regions allows several integrals to be
compared at once. Analyticity on other lines is needed because permuting the
blocks also permutes the slopes. The fields include no assertion about the
local coefficient.

`JacquetFamily.unique` is pointwise in the base parameter. Take slopes
$-i$ and intersect the two initial regions along the real ray. Equality of
the integrals there extends by the identity theorem on the whole complex
line. Flat lifts at its origin give equality on every vector. The proof
allows different regions for the two families. `continues_origin` and
`analytic_origin` give the specializations on the lines of `BlockLine`.
