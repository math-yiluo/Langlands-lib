# The terminal degree shift for standard induction

Let \(\Delta\) be the simple roots of a rational chart, \(K\subseteq\Delta\)
the standard Levi index and \(\Delta_M\) the simple roots of the resulting
Levi chart. In the comparison of the terminal complexes for AGIKMS,
Appendix B, one needs the difference of the two terminal degrees.
`OppositeParabolicData.PairedSeries` records a support index
\(I\subseteq\Delta\) for the entire standard induction and a support index
\(J\subseteq\Delta_M\) for the inducing coefficient, with \(|I|=|J|\).
Both objects have finite length. The coefficient can be given in arbitrary
topologically isomorphic Levi coordinates.

`pairedSeries` constructs this data for an irreducible coefficient. Pull
it back to the standard Levi subgroup. `standardInductionSupport` supplies
\(I\) and the rank \(|I|\) of the induction. The Library theorem
`rationalStandardJacquet_rank` gives that rank for its normalized Jacquet
module in Levi coordinates. The coefficient itself is a quotient of this
module. Indeed `quotient_jacquet_induction` applies first adjointness to
the identity of the induction. The adjoint evaluated on a coinvariant
class evaluates the original function at the identity, which is
surjective by `normalizedInduction_eval_surjective`. Pulling back to the
Levi chart preserves this subquotient relation. Irreducibility therefore
gives a series \(J\) of cardinality \(|I|\). On the ambient side
`InSeries.ofIso` transfers the support and finite length through the
induction chart isomorphism.

`retainedEquiv` identifies \(\Delta_M\) with \(K\) by the simple root
characters of the standard Levi. `PairedSeries.shift` consequently gives

\[
|\Delta|-|I|
  = (|\Delta|-|K|) + (|\Delta_M|-|J|).
\]

`PairedSeries.rank` recovers the rank condition used by the connected
opposite induction comparison. The degree calculation itself does not
require that comparison.
