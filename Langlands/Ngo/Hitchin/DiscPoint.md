# Puncture sections of modifications

In the local factors of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.15, pp. 84–85, choosing a point in the reference torsor over a
puncture turns the transition map into a puncture section of the modified
torsor. This module evaluates the transitions of `DiscRestrictionPairs`
in that way. The base need only be a diagram `U ← K → D` over a scheme
`S`, with arrows `i` and `j` respectively.

`through` lifts the point over `i` to the reindexed torsor over `K`,
applies the given transition, then projects to the torsor over `D`.
`torsorPoint` and `pairPoint` do this for modifications with and without
an associated equivariant map. The map lemmas prove that changing a
modification by a morphism carries its section to the resulting section.
This follows by naturality of the pullback projection and the defining
triangle for the morphism.

For direct restrictions of global objects, projecting this section to the
global torsor gives the original point followed by the open frame and
projection, after identifying the two maps from `K` to `S`. Indeed the
comparison of iterated pullbacks cancels after projection. For pairs one
uses the underlying torsor calculation.

`point_binary_of_open` applies this identity to a map from the product of
two global torsors to a third. If the translated open frame on a chosen
point is given by this map applied to the two framed points, then its
section on the disc is given by the pulled-back map on the two puncture
sections. The proof uses the pullback adjunction and the identity
`TwistBaseChange.point_binary` on each branch. The formula is conditional
on the representative identity on the open.
