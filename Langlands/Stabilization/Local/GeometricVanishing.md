# The vanishing geometric sum in X.7.7

`GeometricVanishing.Statement` is a conditional deduction of (2) on
p. 1238 of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.7. It also gives a finite sum in the endoscopic
coordinates of the selected Levi, as used on p. 1239.

## Scope of the spectral hypotheses

Fix the finite family of local comparison data and a tuple of allowed
finite tests. `Presentation` gives the geometric expansion and the real
charts for a decomposed test of `GeometricComparison` at the original
level. Thus regular support and the two places of relative cuspidality
are required among the finite places. The ordinary and separate stable
identities of `TraceInsertion.Ambient` use the family of height
modulations $b(p)$ starting at this test.

The discrete model and transfer hypotheses are those of `InsertedTests`.
Each modulation has the outside unit and satisfies the Hecke insertion
hypothesis of that result. In particular the individual inserted tests
have the specified simultaneous multipliers, analytic estimates and trace
formulas at possibly enlarged levels. For the full expansions at the
original level the geometric and spectral induction hypotheses concern
these same finite charts and the intervals used in the weighted transfer.
The implication to weighted character comparison and the regular
comparisons at infinity are inputs. `Inputs` lists the named results
for the discrete pairs, spectral summation, induction and proper reduction.

## The zero sums

At every ambient frequency the discrete trace equals the transferred
distribution and the difference of the full spectral expansions is zero.
The two geometric expressions of the ambient group agree. On the selected
Levi the consequence is
$$
 I^{\tilde M}_{\rm geo}(\omega,h^f_V 1_{\tilde K^V})=0
$$
in the coordinates of `CuspidalInsertion.Side.geometric`. Its sum of
unweighted invariant class contributions vanishes. Replacing those
coefficients by `GeometricCoefficients.System.AE` gives a function of
the global classes with finite support and sum zero. Here the coefficient
comparison is part of the proper geometric hypotheses at the selected
Levi. Finiteness concerns this test. A common support bound for families
of varying tests and the isolation of an individual transferred class
are separate issues.
