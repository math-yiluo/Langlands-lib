# Torus weights of a neutral fixed group

The motivating situation is the connected twisted centralizer of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, pp. 148–151. The following tangent calculation also works for general neutral fixed groups over a field with the indicated affineness hypotheses.

`diagramFixedWeights` records nonzero torus characters admitting a nonzero fixed tangent vector in their weight space. It records these characters by their integral pairings with cocharacters. `DiagramFixedWeights.mem_iff` proves that for a torus in the neutral fixed group these are exactly the characters in its root support. The differential of the inclusion is injective, preserves and reflects weights, and has image the fixed subspace by `DiagramEndoscopicCut.fixed_range`. Thus a nonzero vector on either side gives one on the other. `root_range` converts the result to the linear forms of an actual root datum.

`conjugate` proves invariance under transporting both the torus embedding and the endomorphism by one group isomorphism. The differential transports a witness and its inverse gives the reverse inclusion. This permits comparison in pinned coordinates without identifying the two tori by their sets of points.
