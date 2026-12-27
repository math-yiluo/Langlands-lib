# Uniform local constancy of the positive rows

The nearby-parameter comparison of `ToralValues` identifies rational classes and their unit orbital terms. For positive normalization one must also identify the coefficient attached to each class. This module makes that comparison and chooses a common depth for all induced rows before extending the local field.

## Coefficients on corresponding classes

`LieSumData.positive_mass_of_equiv` compares two stabilizers related by a topological group isomorphism. Each measure gives the largest compact subgroup mass one. The isomorphism therefore transports one Haar measure to the other. It also preserves the set of elements whose successive residue-characteristic powers tend to the identity. Consequently the two positive sets have equal mass.

In `ClassMatch.positiveCoeff_eq`, simultaneous diagonalization identifies the first stabilizer with that of a common representative in the ambient group. Rational conjugation then takes this stabilizer to the second one. The mass comparison gives equality of the complex coefficients. `TermMatch.positive_eq` combines this with the matched unit terms in the class sum.

## A single depth for all rows

For a toral representative $X$ of a regular parameter $b$, `StableLieFamily.PositiveDepth` requires the Levi jet bound and the nearby-parameter bounds for all standardized induced families at the restrictions of $X$. Each holds eventually and there are finitely many rows. Thus `eventually_positiveDepth` gives the joint condition at every sufficiently large depth.

Let the characteristic $p$ be prime to the order of the ambient Weyl group. Take an unramified stage of degree congruent to one modulo the order of the given finite group and scalar rows over that stage. If a second parameter has a representative $Y$ satisfying `ToralMatch` with $X$ at a depth as above, `ScalarRows.positiveRow_eq` identifies its entire ordinary positive row with that of the extended parameter. Indeed, the toral match restricts to each induced datum, and divisibility of Weyl group orders gives the required unit condition there. Applying the nearby comparison and the coefficient calculation in each coordinate proves the equality.
