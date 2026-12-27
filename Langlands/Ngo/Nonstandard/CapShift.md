# Shifts in the first variable of the cohomology product

For the cap action in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.4.6–7.4.9, the action of a degree $-1$ class can be studied by mapping
the tensor unit shifted by $1$ into the acting complex. To compare with
the ordinary cohomology pairing one needs the first-variable shift law.
`CapCycles.product_shift` gives this law for cochain models and any integer
shift $a$.

Let $P,K$ be cochain complexes in the abelian monoidal setting of
`CapCycles.product`. For $i+j=n$, start with
$H^i(P[a])\otimes H^j(K)$. Take the product, apply the shift constraint
$P[a]\otimes K\to (P\otimes K)[a]$ and identify the result with
$H^{a+n}(P\otimes K)$. This equals first identifying $H^i(P[a])$ with
$H^{a+i}(P)$ and then taking the product. The convention for shifting the
first variable in `CochainComplex.mapBifunctorShift₁Iso` contributes no sign.

`shiftCycles` uses the map on kernels of the isomorphism of short complexes
at each degree. Its compatibility with the projection to cohomology follows
from naturality. For `cycles_shift`, compose both maps with the inclusion
of cocycles into the total complex. The component formula for `shiftTensor`
then identifies the inclusions of the summands in bidegrees $(i,j)$ and
$(a+i,j)$. Finally, `CapCycles.ext` reduces the product formula to equality
after precomposition with the tensor of the two projections from cocycles.
