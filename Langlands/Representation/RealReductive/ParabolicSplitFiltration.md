# Filtration of a parabolic module by split weights

Let $W$ be a module of the real parabolic pair. A `SplitWeightDecomposition`
presents $W$ as a finite sum of spaces $E_i$ carrying zero Levi modules.
The projections and inclusions are mutually inverse in direct sum coordinates.
The projections intertwine the compact action and the infinitesimal zero Levi
action. In the $i$th coordinate, the real split direction $H$ acts by the
scalar $\lambda_i(H)$. These are hypotheses on the decomposition.

`SplitWeightDecomposition.filtration` constructs a `CoefficientFiltration`
using the heights $h_i=\operatorname{Re}\lambda_i(H_0)$, where $H_0$ is
`P.regularElement`. Its layer parameter is $\lambda_i-\rho$, since the
split action in `realParabolicCoefficientLie` already adds $\rho$.
`filtration_lift` lifts a vector of any layer by its coordinate inclusion.
All projections of strictly lower height vanish on that inclusion.

The construction follows from the defining parabolic actions and the identity
`nilradical_eq_map_iwasawaNilpotentSpace`. First the projections separate
vectors, so each inclusion has the indicated split weight. If
$[H_0,N]=r N$ for $r>0$, the Lie bracket identity forces
$\lambda_i(H_0)-\lambda_j(H_0)=r$ whenever the projection onto $E_i$ of
$N E_j$ is nonzero. In particular it vanishes for $h_i\le h_j$, including
when the heights coincide. Induction over the sum of positive eigenspaces
extends this vanishing to the entire real nilradical. Expanding a vector with
all lower coordinates zero now gives the trivial nilradical action on its
$i$th projection. The three sets of directions suffice by
`complexParabolicLie_le_of_directions`.
