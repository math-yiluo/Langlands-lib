# Simultaneous reversal in stages

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.8, reverse the
occurrences inside every segment simultaneously. This module applies the
unnormalized intertwining operator of §I.1 to that reversal and shows that
it factors over the local segments. The operator on the staged induction
is induced from the local reversal maps, transported to the original
local shapes with reversed offsets.

`segmentReversal_integral_inStages` takes admissible smooth blocks and a
sigma-finite measure on the field for which the field is a Borel space.
It assumes that each local reversal map and the ambient map are given by
weak intertwining integrals for this same measure. Under these hypotheses
the ambient map equals the map induced in stages.

To compare the two operators, evaluate at the ambient Weyl representative
times an arbitrary group element. The representative splits over the
coarse Levi into the local Weyl representatives, whose determinant norms
are one. Levi covariance and the target comparison in stages therefore
give the same tensor of local evaluations as the ambient weak integral.
The tensor reversal identity matches the order of the factors, and
equality of induced sections follows from equality of all evaluations.
