# Dual evaluations on the complementary embeddings

For the comparison of Mœglin–Waldspurger I.6.3(13), `DualNormRoots`
supplies the continuous cocharacters on the parameter side corresponding
to the norm roots. Restriction to the support gives `supportedDual` for
the [first reduction](DiagramDualCoordinates.md). The data also give the
characters corresponding to the asymmetric coroots. On symmetric rows
these characters already occur in the diagram coroot system.

`rawDual` evaluates these characters without changing the sign at an
embedding. On a dual cycle it takes the value $x=s(N\check\alpha)$ at
every embedding. Indeed triviality on the differential and the cycle
equation give invariance of the evaluation. Density of the Weil image
gives an element carrying the embedding back to the base embedding,
where the value is specified. This proves `rawDual_value`.

`weilOrientation` pulls the [action with opposition](DiagramOrientation.md)
back to the Weil group. `dualEvaluation` uses inverse cocharacters and
the inverse $n$-th powers of the characters, where $n$ is the given
coroot multiplicity. This choice gives the opposite signs to the
[geometric coordinates](DiagramEvaluation.md) in the two triangular
actions. The construction does not require a pairing on the enlarged
complexes.

For `outerDualLift` take the value $1$ on the original copy and $x^n$
on the second copy of each asymmetric row. The Weil action preserves
these values. The quotient by the opposite value is $x^{-n}$ on the
original copy and $x^n$ on the second. A symmetric row outside the
support has $x=1$, so both the quotient and the required evaluation
are trivial there.
