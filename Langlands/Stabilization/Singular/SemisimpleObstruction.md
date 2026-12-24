# Character average for the rational image

`SemisimpleObstructionStatement` gives formula (9.6.4) of Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), pp. 394–395,
for one semisimple elliptic geometric class. Use `SemisimpleDatum`, with
simply connected derived group on the reference side, reductive derived
centralizer, and ellipticity for the inclusion of the full reference
centralizer. The `parameters` are the fixed points of the relative dual
centre satisfying the lifting conditions of §4.6. They form a finite
group, and passage to their image in the component group is bijective.

For the component comparison of §6.5, `FibreDuality` collects the
cohomological duality assumptions of `RationalObstructionStatement` on
the fibre. The local evaluations may depend on the adelic point.
`HasAdelicObstruction` asks that every representative yield the same
character after pulling the projected obstruction back to the parameter
group. The statement gives existence and uniqueness of this character
and identifies triviality with membership in the image of localization
from the rational conjugacy classes of the same geometric class.

For each adelic conjugacy class, summing this character over the parameter
group and dividing by the group order gives the indicator of that image.
The formula uses the complex value of the character, with no centralizer
sign included in the average.
