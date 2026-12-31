# The first derivative at a fixed tempered occurrence

`StarFirstOccurrenceStatement` is a reduction for the almost supercuspidal argument of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.2.3, p. 125, with the Jacquet comparisons of Theorems C.1.3 and C.4.3. It packages the first derivative input for a row of the scalar equation (⋆).

Fix a `StarPowerRow` and use its tempered packet occurrence, its assigned Aubert dual and its Jacquet table. `StarFirstOccurrence` asks for parabolics on the occurrence group matching the prescribed parabolics and the table Levis. It also asks for reflection of exponents from the dual to the tempered model, Casselman nonnegativity and the support and integrality conditions of `GoodParitySupport` on that model.

Assume table admissibility, actual Jacquet operators, compatibility of the segment labels with the attached representations and their ranks, and vanishing of transferred packet derivatives for absent blocks of length at least two. Then `StarFirstModel` is inhabited for this occurrence on the inducing group. In particular an attached twist occurring at $(d-1)/2$ with $d\geq 2$ comes from a block of length $d$ in the prescribed parameter. Detection uses the very same Jacquet spectrum. The statement leaves the exponent comparisons and the transfer vanishing as hypotheses.
