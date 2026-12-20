# A compact realization of a common finite action

`Facet.Residual t v` is a finite group $H$ with an action by additive
automorphisms on each `t.grade v d`. There is one group for the position,
independent of the depth. The same datum can be used over different
local fields with the common residue field.

`Facet.Compact f M` describes a compact open subgroup $K$ of the rational
points of the chart group and a surjective homomorphism $K\to H$ with
open kernel. Openness and compactness use the rational point topology.
`positive` is the kernel viewed inside the rational group. Its inclusion
in $K$ follows from the definition as an image under the subgroup map.
The range equality at each depth ensures that `f.reduce` maps onto the
grade. The adjoint action of $K$ must preserve the lattice and induce
the specified action via the group homomorphism. `strict_stable` proves
preservation of the strict lattice by reducing, using equivariance and
applying the strict kernel criterion to the resulting zero.

## Origin

The two reductions and their compatibility are the data used together in
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§2.3, Lemmas 2.3.1 and 2.3.2. The definition separates the common action
from the local homomorphisms so that the resulting test functions can be
compared directly. It specifies the action and topology needed for this
use. It does not characterize a parahoric intrinsically, provide a
reductive model of $H$, or prove existence of a compact realization.
