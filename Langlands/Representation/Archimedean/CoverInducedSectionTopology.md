# Compact derivative topology on normalized induced sections

`coverInducedSectionTopology` uses the full Lie algebra words on the lifted
maximal compact at an arbitrary parameter. At zero this is the section
topology used to define `InducedFamilyCompactPicture`. Compactness identifies
the uniform topology on continuous functions with the supremum norm topology,
giving the coordinate criterion `continuous_coverInducedSectionTopology_iff`.

The parameter twist of a minimal section multiplies by a fixed scalar smooth
function on the cover. The iterated product rule expresses each derivative
coordinate of the twist as a finite sum of scalar derivatives multiplied by
source derivative coordinates. These expressions are jointly continuous in
the source section and the compact argument. Currying gives continuity with
values in the space of continuous functions on the compact subgroup.

The topology and twist implement the common compact realization of normalized
induction used by Bernstein and Krötz in *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, §11.3.
