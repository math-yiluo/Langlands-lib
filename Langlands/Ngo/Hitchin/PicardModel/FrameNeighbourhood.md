# Étale neighbourhoods with prescribed restriction

The chosen lift of the closed subscheme defines a section of the restricted
étale morphism. The section is an open immersion since the diagonal of the
restricted morphism is open. Remove the image of the complementary closed
set under the closed immersion into the neighbourhood. Every test over
the closed subscheme in the remaining open then factors through the section.
This construction retains the full scheme structure of the mark.

For a smooth morphism, choose a standard smooth chart through the image
of each marked point. Shrink the base to an affine open contained in the
base chart and disjoint from the closed image of the part of the mark
outside the source chart. In these coordinates `extend_standard` supplies
the étale neighbourhood. The shrinking argument gives `extend_at`.
For a smooth surjection the restriction to the complement of the mark
covers the other points. Take the coproduct of the resulting maps, one
per point of the base. The section condition is checked on each summand,
and the prescribed restriction is checked on the open cover pulled back
to an arbitrary marked test. The resulting smooth cover need not be finite.
