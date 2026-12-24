# Constructing the two local parameters

`classicalMatrixParameter` proves `ClassicalMatrixParameterStatement`
by restricting both ambient actions to the same spaces.

The diagram action is locally constant. Near $g$ the continuous character
$\eta$ avoids $-\eta(g)$, so equality of squares forces $\eta(h)=\eta(g)$
there. The action of $hg^{-1}$ is trivial by the kernel condition.
Consequently the ambient diagram action is continuous for the module
topology on endomorphisms. Continuity passes to the subrepresentations.

`matrixWeightPairs` supplies simultaneous stability for the parameter
action and monodromy, continuity on the fibres, and the duality between
opposite fibres. On a returning fibre, `pinnedRootMatrices` gives the
signed action on a root basis. To apply `leviRootMatrices`, use the
invertible action of $w$ in the restricted diagram representation and
the identity linear equivalence between its space and the restricted
pair's space. Restrict `read` to the fibre. Its injectivity, the basis
support condition and the conjugation formula with $U$ give the Levi
factor with weights evaluated by $\tau$.

For the p-adic assertion the sign character squares to one by the two
cases of the splitting datum. Use the resulting pairs and restricted
diagram actions directly. For the archimedean assertion forget the
monodromy in each of the resulting equivalences, retaining the
intertwining linear equivalence. The required identifications of
representations and torus values in both assertions hold by construction.
