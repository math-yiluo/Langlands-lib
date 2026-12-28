# Assembling ordinary orbits on the central height domain

Arthur, *A stable trace formula III*, §3, pp. 39–41, uses products of
local evaluations on global Levi classes. In reassembling a product
one needs to know which local projections of ordinary orbits can
occur together, including for singular orbits. Here \(V\) contains
all infinite places.

For each \(v\in V\) take a global ordinary orbital class \(c_v\).
`Joinable` means there is a tuple in the central height domain whose
coordinate at each \(v\) belongs to the projection of \(c_v\) there.
`joinable_iff` proves this is equivalent to the existence of a unique
ordinary class with those projections.

The argument first uses `combinePoints` to take the \(v\)-coordinate
of the \(v\)-th tuple. Character compatibility passes to these
combinations. Indeed, decompose any central translation stabilizing
the combined conjugacy class as a product of translations supported
at individual places. At each place extend the conjugator by the
identity and apply compatibility of the corresponding original tuple.
Multiplicativity gives the assertion.

In `assemble_ordinary` take representatives and semisimple parts
from the defining Jordan decompositions of the \(c_v\). Combine the
representatives and their semisimple parts separately. The prescribed
point is in the orbit of the combined representative by the local
projection formula and central height correction. Hence that
representative is in the height domain. The tuple of unipotent parts
also lies in the domain, so the combined semisimple part belongs to
it as well. The character argument gives a compatible semisimple
class. The Jordan decompositions now define the required ordinary
class. Orbits through one point coincide, and membership is detected
by the place projections. These facts give both uniqueness and the
criterion for the family of projections.
