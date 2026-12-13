# The unitary composition law

Generic uniqueness and continuity.

`unramifiedIntertwiningGroupoidReduction` proves `UnramifiedIntertwiningGroupoidReduction`. Its four assumptions are Iwasawa decomposition, `UnramifiedHyperspecialChamber`, `UnramifiedGenericMultiplicityOne` and `UnramifiedPolynomialIntertwining`. Choose a polynomial family for each Weyl element and divide by its spherical numerator. The radial limits and preservation of standard spherical vectors follow from `UnramifiedNormalizedFamily`.

## Identity and composition

At a character in the approximating sequence from generic multiplicity one, two maps to the same Weyl translate that preserve standard spherical vectors agree. Indeed `CompactSections.spherical` gives a standard vector, so evaluation of its image at the identity excludes the zero map. The scalar relating the two maps must be one by the same evaluation.

Fix a unitary character \(χ\) and approximate it by such characters \(χ_j\). For a product \(wv\), use integral representatives of \(v,w\) to form \(ψ_j=vχ_j\) and \(ξ_j=wψ_j\). Inverse conjugation identifies \(ξ_j\) with the translate by \(wv\). The intermediate sequence tends pointwise to the unitary character \(vχ\). Each of the three spherical numerators is therefore eventually nonzero by `UnramifiedRadialFactors`. Both the composite and the direct operator preserve standard vectors there, hence agree.

Extend a given vector at \(χ\) to a sequence with constant restriction to the level using `UnramifiedCompactSections`. Apply `tendsto_normalized` to the direct operator and to the first operator of the composite. The intermediate vectors are fixed by the same open subgroup by equivariance. Applying `tendsto_normalized` once more gives the limit of the composite. Uniqueness of limits gives equality on the level, and the Iwasawa decomposition gives equality of the vectors. The identity law follows by the same comparison with the identity map, with one application of continuity.

## Sources

The argument isolates the extension of the operator identities of Keys, *Reducibility of unramified unitary principal series and class-1 representations*, §2, printed p. 398, from the generic uniqueness and spherical calculation of Casselman, *The unramified principal series of p-adic groups I*, §3, printed pp. 397–399. It uses the four explicitly stated hypotheses in place of proofs of the geometric and polynomial inputs.

## Restriction to a stabilizer

The last three results give conditional deductions for self-intertwiners. Choose a level representative and a positive direction from `UnramifiedHyperspecialChamber` and extend each section along that radial deformation. The cone and nonvanishing estimates and the uniform limit supply all clauses of `IsNormalizedSelfIntertwiner`. The groupoid operator at a stabilizer element thus has the required uniform normalization. It fixes every standard spherical vector because both restrictions are constantly one. Finally `eq_of_isNormalizedSelfIntertwiner_of_isUniformly` identifies each of the three given operators with its groupoid operator, so their cocycle is the groupoid composition law.
