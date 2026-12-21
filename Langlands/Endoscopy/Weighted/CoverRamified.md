# Ramified cancellation on the centralizer faces

In the ramified alternative of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4(i), pp. 154–155 and §6.1, p. 158, the Lie sum
vanishes before an absolute normalization of the multiplier is needed.
This module applies `RamifiedDiagram.Refinement.cancels` to the rows in
`CoverTransfer`.

`RamifiedOrigin` relates one twist in a `MatchedFamily` to the pinned
ramified diagram over the separable closure. It asks for a refinement
of the diagram, an equivariant transport from the twisted orbit, equality
of the pulled-back character and of the base value, and a comparison of
points after scalar extension. For each refined rational representative,
`MatchedFamily.at_index` already identifies the common factor with the
factor of this twist. `RamifiedOrigin.factor` applies the transport to a
geometric transporter of the representative and identifies that same
factor with the rational factor in the diagram.

`RamifiedOrigin.Changes` specializes the integral changes of variables
to a face and the system of quotient measures used for its orbital
integrals. The equivalence on classes and the embedding of points come
from the original class descent. `RamifiedOrigin.cancels` uses the factor
comparison and these embeddings to give cancellation for this face.

`ramified_descent` assumes the cover and projection results, exponential
decomposition, regular comparison, the charts and evaluations entering
`matched_descent`, and compact volume one on the orbit stabilizers.
For each normalized choice of measures it also requires a ramified
origin with changes of variables at every face. The proof uses
`ClassChart.agrees_of_standard` and takes the scaled grouping from
`matched_descent`. Every twist over a given face changes only the scalar
in its common row. Thus one ramified origin per face suffices, by
`ClassDescent.scaled_cancels`. The resulting grouping retains the full
index set of twists and faces, and every row cancels. The construction
of the input charts and changes of variables remains a hypothesis.
