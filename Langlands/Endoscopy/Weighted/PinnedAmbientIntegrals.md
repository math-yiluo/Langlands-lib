# A fixed group formula for the pinned unramified family

For the original integrals in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.3 and 5.4, `AmbientIntegrals` records one invariant metric, one character with the prescribed restrictions, and the defining group integral presentation for all regular labels. The labels refer to the original group representatives. The metric and character do not depend on the matching row or the semisimple part.

`AmbientIntegrals.arrangement` selects the compatible root arrangement for any centralizer Levi by the fixed metric construction. Its ambient weight equals the original one. Rewriting just this function in the group formula gives `atLevi`, with the same Haar and quotient measures and the same discriminant.

In §5.4(ii), a positioned unramified matching family supplies the list of centralizers and the map from the surviving classes to the original labels. `Positioned.originals` restricts the formula along this map. `Positioned.measured` applies the pinned integral construction with the resulting presentations. Its output supports both the equivariance calculation on the faces and the weighted group expansion of `CommonTwists.Covers.Integrals`. The pinned factors and geometric neutral subgroup description are still inputs. This construction does not use an unramified alignment to describe a ramified datum.
