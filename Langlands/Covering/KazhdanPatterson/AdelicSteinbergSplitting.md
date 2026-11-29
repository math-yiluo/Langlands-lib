# Rational descent for the adelic special-linear pushout

For a family of field embeddings, map the rational Steinberg group
to each local Steinberg group by scalar extension, and then to its
central pushout. Express these local maps in coordinates adapted
to the local level splittings using `steinbergFieldPushoutLevelMap`.
The right coordinate is the
corresponding rational matrix at each place. On the Steinberg
kernel, the left coordinate is the local coefficient of the
scalar-extended kernel element.

If each rational root generator lands in the lifted level at almost
every place, the same holds for all rational Steinberg elements,
by generation. The restricted local maps then give a homomorphism
to the adelic extension. If the torus-defect quotient projects
injectively to the rational special linear group, the kernel of
the rational Steinberg projection is the normal closure of the
torus defects. A product-one identity on their local coefficients
therefore makes the homomorphism kill the full kernel.
`steinbergAdelicRationalLift` descends such a family of compatible
local maps to the rational matrix group, with the diagonal projection.

Kazhdan and Patterson, *Metaplectic forms*, §0.2, printed pp. 49–51
(PDF pp. 16–18), construct the restricted extension and obtain a
rational splitting by applying reciprocity on the rational Borel
and extending by Bruhat decomposition. The construction here
obtains the special-linear descent through the Steinberg
presentation. It uses the indicated presentation identity, the
local level splittings, almost-everywhere level membership on root
generators and reciprocity on torus defects.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
