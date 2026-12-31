# Rational directions and incident alcoves for the Hecke indices

`Inherited.Parabolic.exists_adapted` constructs a base point `c₀` satisfying
`Transport.Adapted v₀ c₀ q`. The special position lies in the closure of the
alcove, the displacement is regular on the relative roots, and every root
positive on the displacement belongs to the parabolic. At any position `v`,
`Chart.Realizes.exists_lowerAlcove` gives a point satisfying
`Transport.LowerAlcove v₀ v`. In fact the construction preserves the strict
negative signs towards `v₀` on every root, so the depth-zero occurrence
condition in `LowerAlcove` is unnecessary for this choice.

These are the choices of a base alcove and the first incident alcove in
`HeckeIndexStatement`. Their geometric models are the alcove defining the
positive system in Waldspurger, *Endoscopie et changement de caractéristique,
intégrales orbitales pondérées*, §4.3, p. 1777, and the choice of $\varphi_1$
in the proof of Proposition 4.5, p. 1780
(`waldspurger-2009-changement-integrales-ponderees`, SHA-256
`583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`).
The argument below proves the required sign and incidence conditions at
arbitrary rational positions, including when some root values have
denominator divisible by the residue characteristic.

## Construction

`Transport.exists_regular_refinement` perturbs an invariant rational direction
by induction over the finite set of roots. When a root vanishes on the
current direction but lies outside `minimalRoots`, choose an invariant
direction on which that root is nonzero. Add a small positive rational
multiple of it. Continuity on the rational line ensures that previously
nonzero root values stay nonzero and that negative values stay negative.
The resulting direction vanishes only on `minimalRoots`.

For such a direction `l`, `Chart.Realizes.exists_incident` chooses a positive
rational `s` for which `v + s • l` is regular and its alcove has `v` in its
closure. `Chart.Realizes.wall_grid` gives one discrete grid containing all
wall levels. By `grid_near` and finiteness of the roots, choose `s` so small
that at every parameter in $(0,s]$ a root value on this grid has to coincide
with its initial value. Meeting a wall would then force its defining root to
vanish on `l`. Such a root belongs to `minimalRoots`, so it has constant
value on all positions by `Chart.Realizes.exists_direction_sub`. This
contradicts the properness of the wall. Parametrizing the segment proves the
closure condition. The proof includes the case of no walls.

For the lower alcove, apply `exists_direction_sub` to `v₀` and `v` to match
the root values of their difference by an invariant rational direction, then
refine and take this short step. For the base alcove, start with the integral
form of `Inherited.Parabolic.exists_signed_direction`, whose nonnegative
roots are exactly the parabolic roots. Every root outside the parabolic
stays strictly negative through refinement and positive rescaling, as required.
