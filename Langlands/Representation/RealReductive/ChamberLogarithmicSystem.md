# The real chamber system in logarithmic coordinates

The change of variables follows the passage from the finite differential
system in §4 of Casselman and Miličić, *Asymptotic Behavior of Matrix
Coefficients of Admissible Representations*, Duke Math. J. 49 (1982),
869–930, to the logarithmic equations in §5, pp. 887–888.

`chamberLogarithmicCoordinates` uses a basis of the central split part and
the negatives of the simple-root values as coordinates on the split Lie
algebra. The simple-root coordinates are negative on the open positive
chamber. Exponentiating them gives `simpleRootExponential`. The central
coordinates range over the whole real coordinate space.

`chamberLogarithmicJets` packages the bounded split derivatives of the
compact translates in these coordinates. To prove smoothness, the proof
expresses each jet near a split point as the evaluation of a smooth
function in a translated exponential chart. The split exponential
addition law identifies this chart expression with the jet on the split
part.

`exists_chamberLogarithmicJetSystem_on` transports the directional equations
from `ChamberSplitJets` to the coordinate vectors. Each matrix entry has
a holomorphic representative in the simple-root exponentials on the
nonvanishing domain of the radial denominators. The finite matrix action assembles these entries into
holomorphic endomorphisms of the jet space. Expanding a real direction
in the coordinate basis gives the full Fréchet derivative equation.
`exists_chamberLogarithmicJetSystem` specializes the result to the unit polydisc.
