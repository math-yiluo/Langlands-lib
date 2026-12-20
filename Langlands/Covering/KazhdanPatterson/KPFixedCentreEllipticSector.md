# Elliptic character values in a nonzero sector summand

`KPTraceCoverData.HasEllipticStarComponent` asks for a twisted local model
of the given submodule with the properties of `IsSectorModel`, including
unitarizability, genuineness and the specified central character. For some
ordinary element $x$ with $x^n$ regular elliptic, the model has a nonzero
character value at the normalized star lift of $x$.

`IsEllipticPowerFactor.starComponent` applies to a discrete genuine
summand with the prescribed central action in a sector expansion for a
restricted test. The central characters are compatible, the invariant
quotient measure is finite and nonzero, and the summand has nonzero weight.
At any finite place where the averaged test satisfies
`IsEllipticPowerFactor`, the summand has `HasEllipticStarComponent`.

The proof takes the splitting and the two tests $u,y$ from the factor and
uses `exists_fixedCentreComponent` with no lifting requirement. The Haar
measure on the twisted cover is right invariant by the modular character
formula. Central Haar measure is right invariant by commutativity.
`kpTraceCover_fullProducts` and `HasKPSectorWeights.nonzero_twisted` give
nonzero local trace on $y$ after transport by `traceLocalHomeomorph`.
The genuine trace identity then gives nonzero trace on $u$. Its support
over elliptic powers permits `hasKPEllipticStarValue_of_trace`.

This character nonvanishing conclusion does not assert
`IsKPFinitePlaceEllipticComponent`, which requires a local lift to an
essentially square-integrable ordinary representation.
