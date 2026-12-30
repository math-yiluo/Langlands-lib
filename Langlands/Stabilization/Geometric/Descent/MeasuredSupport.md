# Orbital support of measured descent

The full distribution space in Arthur, *A stable trace formula II. Global
descent formulas*, §1, p. 16, can contain nonorbital coordinates. The
invariant elliptic input is supported on orbital indices by *A stable trace
formula I. General expansions*, §§2 and 7. This module proves an internal
support result for the **individual terms** of the transported unipotent
sum. It explains why a nonorbital ambient basis vector receives zero even
before any summation over the rational classes.

`InvariantTerm.Rows.orbital_of_ne_zero` works in the adapted basis. Row
projection expresses a nonzero unipotent coefficient as a sum over lifts
of that label. At least one summand is nonzero. For this row the matching
of measures and the basis condition identify the transported unipotent
vector with the ambient orbital vector in the same part.

`MeasuredOrbit.atLabel` evaluates the component sum against any ambient
basis vector using the original coordinates. In `orbital_of_contributes`
assume the vector is in the part of the measured presentation and a single
term is nonzero. The unipotent coefficient stays nonzero under rescaling,
so the preceding argument gives an orbital vector in the assembled basis.
Undo assembly and both diagonal changes. The nonzero line scalar then
identifies a nonzero multiple of the original ambient vector with a
nonzero multiple of an original orbital vector. Linear independence of the
basis of that part identifies their labels.

`atLabel_zero` assumes the descendant levels and unipotent projection
statements, `ProjectionData` at the orbital label defining the presentation,
and `Inputs` for the same ambient raw function. It obtains the normalized
block and its rows and concludes termwise vanishing of the invariant inner
sum for any nonorbital basis vector in the same part. This argument places
no orbital restriction on the range of unipotent labels being summed.
