# Matching compact tests for a fixed-centre character lift

`IsKPCuspWindowPair` is a local condition on an ordinary Schwartz–Bruhat test
and a function on the twisted cover. The ordinary test has integrable,
vanishing two-sided constant terms. The function on the cover is locally
constant, compactly supported, transforms by the inverse coefficient character
and satisfies `IsCoverSupercuspForm`. For the specified central characters
and measures, their central averages satisfy `KPHeckeIntegralIdentity` at the
star lift of each $x$ with $x^n$ regular semisimple.

`IsKPCharacterLiftWithCentre.exists_cuspWindowPair` constructs such a pair,
with nonzero trace on the ordinary representation. It applies over a
nonarchimedean local field of characteristic zero in positive rank, with a
primitive $n$-th root, either convention for the Hilbert pairing and the
specified torus formula on the diagonal. It assumes a fixed-centre character
lift with unitary central characters, triviality of the ordinary scalar
character on the $n$-th roots of unity, ordinary supercuspidality and covered
quasicuspidality. The ordinary group Haar measure and both central Haar
measures may be chosen independently.

The proof combines the degree cutoffs of `KPFixedCentreOrdinaryWindow` and
`KPFixedCentreCoverWindow` with the orbital calculation of
`KPFixedCentreCoefficientMatch`. First, a nonzero smooth representation with
unitary central action has an open central character kernel. On both sides
the determinant kernel together with the centre has finite index, and
cuspidality gives compact support on that kernel for each smooth coefficient.
`UnitaryCentralCharacter.hasCompactSupport_coefficientNorm_of_finiteIndex`
then gives compact support for the norm on the central quotient. Continuity
puts that norm in $L^2$.

Choose Haar measure on the covered central quotient and push it to the
ordinary central quotient. The ordinary cutoff gives a nonzero trace and a
normalized coefficient for this projected measure. On the cover, choose a
normalized coefficient for the original measure, apply the cutoff and scale
by `kpCoefficientScale`. Its kernel law follows from the action on the lift
and unitarity of any character of the finite kernel. Replacing the central
averages by these normalized functions reduces the matching to
`IsKPCharacterLift.orbital_of_coefficients`.

`IsKPCharacterLiftWithCentre.exists_selectingWindowPair` retains one more
property of this construction. The covered central average is an inverse
matrix coefficient of the given lift. Indeed, right invariance of Haar
measure on the covered central quotient gives inversion invariance, and the
nonarchimedean topology supplies compact open subgroups inside any open
subgroup. Thus `IsKPNormalizedCoefficient.inverseCoefficient` applies to
the scaled coefficient. Forgetting this property gives
`IsKPCharacterLiftWithCentre.exists_cuspWindowPair`.
