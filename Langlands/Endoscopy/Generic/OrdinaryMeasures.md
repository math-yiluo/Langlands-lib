# Common integration parameters for ordinary Lie transfer

`OrdinaryMeasuresStatement` constructs the data used to pass from
pointwise Lie kernel comparison to integral formulae for the normalized
tests in AGIKMS, *Local Intertwining Relations and Co-tempered A-packets
of Classical Groups*, Appendix D.3.

Let \(C\) be an ordinary context and \(D\) ordinary data over a
characteristic zero nonarchimedean local field with chosen algebraic
closure. Assume `C.CarriesRoots`, `OrdinaryGeometry C D`, compatibility
of the three kernels for a common character, and the two pointwise
comparisons for \(D\) and for identity endoscopy on the target. Assume
also `OrbitalHoweStatement`, `OrbitalBoundStatement` and boundedness on
compact sets of the target kernel as a function of its second variable
for each regular first variable. These statements use the base universe.

There is a topological parameter space with measurable open sets, a
measure on it and a family of ordinary rows. There is also a quotient
map on the target Lie algebra whose fibres are the stable classes.
Composing the target points of the rows with this quotient map gives
an open embedding. For these choices `OrdinaryIntegrals` holds. In
particular the two changes of variables for regular weights use the
same measure on the parameter space. The Cartan systems, charts,
weight regularity and open conull row loci required for this construction
are obtained in the proof.
