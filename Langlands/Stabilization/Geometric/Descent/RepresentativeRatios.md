# Local unipotent normalization on a finite set of representatives

`RepresentativeRatios` specifies the orbital normalization of Arthur, *A stable trace formula I*, §1, pp. 18–19, (1.4), for the local unipotent classes needed in the component action in *A stable trace formula II*, §1, pp. 11–13, (1.4) and its derivation. This is a condition on a chosen basis and finite lists of local representatives. For each unipotent tuple in the indicated component of the height domain drawn from those lists, there must be an orbital label, a quotient measure and a nonzero complex ratio satisfying `DistributionBasis.OrbitalRatio`. This includes the orbit equation, integrability on the tests, and the value comparison. The hypothesis permits arbitrary choices of measure scale and concerns local classes even when they have no global representative.

The module proves the following consequences internally.

* `rescale` extends a ratio to a second quotient measure at the same point. The second measure is a positive real multiple of the first by `orbitalScale_spec`. Integrability persists and the ratio is multiplied by that scalar.
* `atPoint` chooses local representatives conjugate to a given unipotent tuple. They too are unipotent and lie in the height domain. Central correction puts a simultaneous conjugator in that domain. Moving the representative measure by inverse left translation gives the same orbital integral at the new point. Rescaling now gives a ratio for the prescribed measure there.
* `transportable` applies this to `liftPoint` and the particular measure `liftMeasure`. The semisimple part of the new point is the identity at every place, so uniqueness of its semisimple class places the orbital label in the required component of the unipotent basis. The measure preserving comparison `liftTransport` supplies the transportation of the resulting lift under each element of the local lift group.

In particular the normalization condition requires no equivariance of its individual measure choices.
