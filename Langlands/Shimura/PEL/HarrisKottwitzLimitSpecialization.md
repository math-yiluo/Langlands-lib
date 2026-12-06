# Specialization of diagrams of torsion étale cohomology

Take a smooth proper scheme over a strictly henselian local ring and a diagram
of coefficient sheaves on the scheme. Each sheaf is finite locally constant
and is killed by a nonzero integer invertible on the base. The integers may
vary across the diagram, as they do for the stages of an adic coefficient
system.

`geometricFibreCohomologyNatIso` assembles the smooth proper fibre comparison
isomorphisms into a natural isomorphism. The commutative square for each change
of coefficients follows from `cohomologyPullback_naturality`.
`geometricSpecializationNatIso` compares the two fibre cohomology diagrams
through the cohomology of the model. `geometricSpecializationLimitIso` applies
the limit functor to this comparison. The limit comparison intertwines
diagram endomorphisms when the comparisons in each degree and at each
coefficient stage intertwine their components.
