# Ordinary cohomology and limits with a finite Čech cover

Fix a finite open cover of a topological space and an inverse sequence
of sheaves of modules. Assume that the stages and the limit sheaf are
acyclic for the term functors of the cover. In the chosen degree assume
that the two Čech terms incident to the incoming differential are finite
at every stage.

`finiteOpenCoverCohomologyLimitIso` identifies the ordinary cohomology
of the limit sheaf with the limit of the ordinary cohomologies. Its
forward map is the canonical map `limit.post` induced by the projections
from the limit sheaf. The cover is used to prove invertibility.

The Čech complex functor preserves limits because each term is a linear
Hom functor out of a fixed term of the free Čech nerve. Homology of the
limit complex agrees with the limit of homologies by the finite-term
homology comparison. Naturality of `finiteOpenCoverCohomologyIso` for
the projections from the limit sheaf identifies this isomorphism with
the ordinary cohomology comparison.
