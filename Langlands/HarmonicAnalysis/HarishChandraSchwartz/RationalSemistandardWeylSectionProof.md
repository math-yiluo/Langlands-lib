# Actual Weyl comparison of smooth intrinsic semistandard sections

This module proves `ClosedSectionComparisonStatement` of
`RationalSemistandardWeylSectionStatement` as `closedSectionComparison`.
Assume `HasIntrinsicSourceNormalization` for the source normalization `D`.
The statement then has two conclusions. First, there is a comparison family
on all inducing representatives of the orbit that is actual, natural under
every isomorphism of inducing representatives, and realized by a linear
equivalence of smooth orbit sections that respects the prescribed compact
levels. Second, any two actual families for the same data are equal.

The comparison keeps the prescribed source quotient Haar measure at each
actual inducing representative. On the target side it uses that measure
transported by inverse Levi conjugation. This applies the normalized
intertwining operators of Waldspurger, *La formule de Plancherel pour les
groupes p-adiques* (2003), V.3.1–2 (p. 295), in the fixed compact
realizations of IV.1 (pp. 275–278), to the smooth orbit sections defined in
VI.1 (pp. 295–296). Waldspurger relates sections on associate orbits by this
comparison in VI.3 (p. 306).

## The reduction

`closedSectionComparison_of_exists_realizes` reduces the statement to the
existence of a realizing smooth section equivalence for every actual family
that satisfies inducing naturality. The other parts come from:

- `exists_actualFamily` for existence of an actual family.
- `actualFamily_natural` for inducing naturality.
- `respectsLevels_of_realizes` for the compact levels.
- `actualFamily_eq` for independence.

## The final proof

`closedSectionComparison` supplies the realizing equivalence. It proceeds
in three steps.

1. `nonempty_baseActualComparison` gives a certified actual comparison `U`
   of the base inducing object from the source normalization.
2. The target premise of `exists_realizes_of_targetChart` is discharged by
   `targetCompactAt_comparison` of `RationalSemistandardWeylSectionTargetDynamic`,
   with the fixed target chart equivalence `targetChartEquiv` of
   `RationalSemistandardWeylSectionTargetComparison`.
3. `exists_realizes_of_targetChart` then gives, for each actual family with
   inducing naturality, a linear equivalence of smooth orbit sections that
   realizes it.
