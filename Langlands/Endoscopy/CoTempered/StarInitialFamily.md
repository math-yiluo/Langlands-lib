# Initial comparisons for the assigned Aubert duals

`StarInitialFamilyStatement` specializes the construction of `InitialRowStatement` to the common field of a marked case. The mathematical inputs come from AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 7.2.2(3), pp. 123–124, and §7.3.

Restrict to the ambient degree. Assume second countability on the table groups, the lower component claims and early input, packet pairings, the standard Levi condition, admissibility, a tensor catalog with packet coordinates, ordinary determinants and the trivial endpoint. Fix a power row and its inducing parabolics. The common Jacquet datum matches the ranks and attached segments and realizes the operators of the row. Assume standard modules for the assigned Aubert duals of the tempered occurrences and the bounded segment comparisons for present blocks of length at least two.

`StarInitialFamily.Models` records the additional initial data on the extension of the marked case, with the ground field in its canonical topology. These include the Haar system, unitary labels, inducing operators with the assigned duality, a tower capped at the ambient degree, reflected entries, duality of attached labels, matching Levis and actual induction at the specified length-one labels. The predicate also requires `InitialRow.Models`, the word models at the indicated nonzero coefficients, and the move comparisons for the reflected datum.

The conclusion `InitialDirect.AtRow` supplies the local and negative models used in the almost supercuspidal branch. It does not require deciding whether that branch occurs.
