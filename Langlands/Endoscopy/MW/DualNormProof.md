# Transposition and dual points

`dualNorm` proves `DualNormStatement`. The two composition formulas follow
by cancelling the Chevalley lattice equivalences with their inverses. If
the torus morphism $j$ is monic, cancel it on the right to obtain
injectivity on cocharacters.

The formula for the Chevalley lattice pairing identifies the two sides of
the transposition identity with degrees of composites of the same three
maps, a cocharacter, $j$, and a character. Associativity identifies these
composites. To compute the image of a complex point, evaluate on every
Chevalley character. The character composition formula and the evaluation
formula `gmPoints_charOf` give exactly precomposition by `DualNorm.pull`.

Finally, for geometric pinnings the root data use the actual lattice
pairings. Apply transposition to a character pulled back by $\xi$ and
use associativity once more. Perfectness of the target pairing now
identifies `DualNorm.pull` with postcomposition by $\xi$. Substitution in
the point formula gives `TwistedTransferFactor.pullDual`.
