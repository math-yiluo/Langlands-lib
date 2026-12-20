# Detecting a comparison by ambient points

These lemmas implement the point description of a homomorphism from
the pullback of the section group to the stabilizer. For an action on
$Z$, an arrow $\chi:Z\to C$ and an arrow $\epsilon:C\to Z$, write $J$
for the stabilizer along $\epsilon$. The construction works without a
section identity.

`SectionPoint.read` evaluates a homomorphism into the pullback of the
acting group using the base change equivalence on points. Applied to
the fibre inclusion this agrees with `Scaling.incl`. Lifting an element
fixing $\epsilon(c)$ to the stabilizer shows that all such elements arise
this way. The map `Scaling.evalHom` then proves `sectionAt_mul`.

For $x:T\to Z$, `SectionPoint.input` reads points of $\chi^*J$ over $x$
as the elements fixing $\epsilon(\chi(x))$. It is surjective onto these
elements by base change. `sectionAt_input` computes ambient evaluation by
first applying the given comparison to this input, then reading the
point of the stabilizer. The two projections of the pullback identify
the input used by `sectionAt`. Finally the stabilizer inclusion is monic,
so evaluating at the identity of the source scheme detects equality
of comparisons.

The last two lemmas translate conjugation equivariance between the
`sectionValue` and `sectionAt` formulations by using the same point
of the section group at both parameters.
