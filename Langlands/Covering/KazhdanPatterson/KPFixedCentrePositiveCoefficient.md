# Positive traces for the supercuspidal selecting pair

`IsKPNormalizedCoefficient.positive_trace` applies to an irreducible representation
square integrable modulo the centre with a given central character, under the
local topological hypotheses in the theorem. If the central average of a test is
a positive real multiple $t$ of a normalized coefficient, its trace is strictly
positive real. The measures on the group, centre and central quotient may be
chosen independently, subject to the invariance conditions of the theorem.

Write the normalized function as $d\,\overline{\ell(\pi(g)v)}$, with formal
degree $d$ and $\ell(v)=1$. Use unitarizability to represent $\ell$ by a vector
$w$ in an invariant Hermitian form. The functional $L$ associated to $v$ then
satisfies $L(w)=1$ and the conjugated coefficient is $L(\pi(g^{-1})w)$.
The central integration formula `integratedAction_dual_centerAverage` reduces
matrix elements of the test operator to integrals on the quotient. The compatible
quotient measure, transported to the group quotient, differs from the measure
used in the formal degree by a positive Haar factor $c$. Schur orthogonality
cancels $d$ and gives the operator $x\mapsto ctL(x)w$, whose trace is $ct$.

`IsKPPositiveSelectingTest` requires positive real trace and the inverse
coefficient property of the central average for the same representation.

`IsKPCharacterLiftWithCentre.positiveSelectingComparison` refines the local
construction of `IsKPCharacterLiftWithCentre.selectingComparison` for a
supercuspidal ordinary representation and its prescribed genuine lift. It uses
the two coefficient windows from `KPFixedCentreMatchedWindows` and the passage
to a comparison pair in `IsKPCuspWindowPair.comparison`. This preserves the
ordinary test and the central average on the cover. The ordinary coefficient
has scale one and the genuine coefficient has scale `kpCoefficientScale`, the
positive character lift constant divided by the nonzero degree of the cover.
Thus both traces are strictly positive for the prescribed Haar measures, and
the covered average still has the inverse coefficient property used for
selection. The lift and the central character compatibilities are hypotheses.
