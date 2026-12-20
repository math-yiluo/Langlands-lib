# Cocharacter relations from a common tame label

The twist of the Galois action in Waldspurger, *Endoscopie et changement
de caractéristique. Intégrales orbitales pondérées*, §7.1, p. 1811, is
computed using a lift of the stable label. `RegularParameter.Matches.common_lift`
chooses one list in that label orbit and realizes it in both tame fields by
`RegularParameter.HasLabel.representative`. The corresponding geometric
points represent the two original parameters.

A `LabelledChart` fixes such a list, a tame point with that label, a
`ToralChart` on the geometric characters of a torus and an integral
cocharacter chart preserving the pairing. These data depend on the field.
`Reconstructs` is `LabelLatticeActionStatement` at this chart. The
comparison below assumes reconstruction in each field and that the Weyl
group order is a unit in the algebraic closure of the residue field.

## Image of the action

`actionRange` uses only the shared data. Its elements are the actions
\(w\rho(\pi_0(\gamma))\) on characters, for a tame operator with
residue action \(\gamma\) and a Levi Weyl element \(w\) whose combined
action on the list fixes it, including the operator on each graded line.
`character_range` identifies this set with the image of the absolute
Galois action in the chart. In one direction restrict to the tame
field and choose the corresponding operator. In the other, realize
the operator on that field and lift by surjectivity of restriction
from the separable closure. Reconstruction identifies the resulting
linear maps in both directions. `mass` also extracts the common
`labelMass` as the reduction mass of this chart.

## Relations between lifts

`projection` sends a common cocharacter to the actual torus
coinvariants. `pairing_action` transfers a cocharacter action across
the pairing to the inverse action on characters. Thus inclusion of
the ranges on characters implies inclusion of the ranges on
cocharacters, by perfectness of the pairing. Applying this in both
directions and using `coinvariants_eq_iff_of_range` proves
`projection_eq_iff`. Two cocharacters have the same image in the
first field exactly when they have the same image in the second.
This gives the hypothesis on relations in `IsOrdinaryIndex.equiv`
for matching rational classes with a fixed lift of the label.
