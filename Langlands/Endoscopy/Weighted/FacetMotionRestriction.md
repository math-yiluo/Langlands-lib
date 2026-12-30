# Separating the subgroup embedding from cocharacter transport

The two-field geometric lifting question can be reduced to two assertions
concerning one field at a time. Both assertions are internal and stated here
as hypotheses for `motionGeometricLift_of_restriction`. In each assertion
work over a nonarchimedean local field $F$ with a field frame for the finite
residue field $k$, a tame frame and a tame grading. Assume
`WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`.
Residue points are geometric points over an algebraic closure of $k$.

* `OriginRestrictionStatement` uses a generic restriction $j:C\to C_0$
  and a split restriction $f:S\to S_0$ for the same inclusion $R\subseteq R_0$.
  The ambient charts $C_0,S_0$ are normalized by the same words $W$ and
  $S_0$ is rational. Take any origin models for $(C,S)$ and $(C_0,S_0)$.
  The assertion asks that $j(x)$ reduce to $z$ in the ambient model exactly
  when $x$ reduces to some $y$ in the smaller model with $f(y)=z$.
  `ReducesPoint` requires one integral section realizing both the generic
  point and the specified reduction.
* `OriginTransporterLiftStatement` takes charts $C,S$ normalized by the
  same words $W$, with $S$ rational. For any origin model of $(C,S)$ and
  any relation on cocharacters it asks that a residue point conjugating
  every related pair lift to one integral point conjugating all those pairs. The condition uses the complete cocharacters,
  evaluated at every nonzero scalar. It is motivated by lifting a transporter
  for a split torus with smooth centralizer.

First produce a split chart for the common subgroup. Under both numerical
bounds `Chart.Restricts.closedSubsystem` shows that the generic inclusion
gives a closed subsystem of roots. In the enclosing split chart take a
diagonalizable group whose character restriction kernel is the subsystem
lattice. The connected centralizer gives the split subchart. Composing the
inclusions shows that this chart inherits the original word normalization.
It also inherits rationality from $S_0$. Thus the lifting hypothesis applies
in the second field, using the smaller origin model provided by
`originModelExistence` under the same bounds and common normalization.

Every unit of the algebraic closure of the residue field lifts to a unit in
the valuation ring of the separable closure. On the split chart, the
cocharacter value is defined by the perfect pairing with characters. The
power evaluation of every character then shows that the generic and special
values at these units correspond under the torus reduction of an origin
model. The reduction homomorphism commutes with conjugation. Thus any
cocharacter pair transported by a generic integral point is transported by
its reduction.

To combine these facts, use the restriction hypothesis in the first field to
obtain a reduction in the common split subchart. Apply the preceding result
to all prescribed pairs. The lifting hypothesis in the second field produces
a generic point in the subgroup with those pairs. Its image has precisely the
original reduction by the restriction hypothesis in the second field.
