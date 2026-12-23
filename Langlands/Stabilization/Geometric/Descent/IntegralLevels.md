# Integral subgroups in coefficient coordinates

The indicator in Arthur, *A stable trace formula II*, §1, (1.4), concerns
rational classes with local conditions away from a finite set of places.
For a component of a global $K$-group, `GlobalKGroup.integralLevels` puts
the distinguished finite-place subgroups into the coefficient point groups
used by `Descent.Levels`. It takes the whole group at each infinite place.

`ComponentLocalization.fromPlacePoints` changes the completion coordinates
back along `AtPlace.equiv`, uses the inverse base change identification of
points, then applies the component isomorphism. The two inverse identities
with `toPlacePoints` follow by functoriality. Continuity follows by composing
the continuous maps for these three steps. On an adelic point the result is
the local component projection, by composition of the two coefficient maps.

`GlobalKGroup.restricted_integralLevels` shows that a family of coefficient
points comes from an adelic point exactly when it belongs to these subgroups
at all but finitely many places. Transport the family to the local components,
apply the restricted product property of the global identification, and
use finiteness of the infinite places. Applying this equivalence to a
diagonal adele gives `localSection_mem_integralLevels` for every rational
point. Finally `boundedOutside_iff` compares the two formulations of
boundedness outside $S$ by transporting compact subgroups in each direction
along the continuous inverse maps. This last comparison works for any $S$.
