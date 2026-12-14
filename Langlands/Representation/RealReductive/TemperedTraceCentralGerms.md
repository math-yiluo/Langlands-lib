# A common tempered trace representative for the Casimir and central equations

`HasTemperedCentralRepresentative` asks for a smooth representative on the
Harish-Chandra regular set, equal to a specified function on the group regular
set. It packages the Casimir equation for its distribution, conjugation
invariance of the representative, the regular germ equations with a prescribed
central scalar, and a polynomial growth bound after multiplication by the
square root of the absolute discriminant.

`hasTemperedCentralRepresentative_of_trace` proves this for an irreducible
tempered representation of an inner-type group equal to its zero group,
given its regular trace character with trivial split character and its
infinitesimal character on the Harish-Chandra module.

The full slice supplies unitarity, and the split Lie component is zero.
Transport Haar measure to the group by `fullSliceEquiv`. As in
[DiscreteSeriesCasimirRepresentative](DiscreteSeriesCasimirRepresentative.md),
the integrated manifold tests are integrated full-slice tests, so the trace
identity gives trace class. The trace distribution is invariant and satisfies
a Casimir eigenvalue equation. The specified central character gives the
full distributional equations by `hasDistributionCentralCharacter_of_trace`.
Applying `exists_regularEigenfunctionGerms` to this same distribution yields
the representative and the local equations together.

The generalized fixed dimension is conjugation invariant, so the regular
class identity extends to the whole group by zero outside the Harish-Chandra
regular set. On the group regular set the representative and the given
character are continuous with equal test integrals, hence agree pointwise.
This comparison only uses inclusion of that set in the Harish-Chandra regular
set. The polynomial bound follows from
[TemperedCharacterBasicInequalityProof](TemperedCharacterBasicInequalityProof.md).
