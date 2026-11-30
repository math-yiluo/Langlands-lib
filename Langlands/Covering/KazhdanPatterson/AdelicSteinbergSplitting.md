# Rational descent for the adelic special-linear pushout

For a family of field embeddings, map the rational Steinberg group
to each local Steinberg group by scalar extension, and then to its
central pushout. A local level splitting is a homomorphism from the
level subgroup to the local pushout extension; the adapted coordinates
are the change of coordinates by the normalized cochain read from it,
and they agree with the splitting on the level, with adjusted cocycle
trivial there, when the splitting projects to the inclusion of the
level, which is assumed in those statements. Express the local maps in
these coordinates using `steinbergFieldPushoutLevelMap`.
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
therefore makes the homomorphism kill the full kernel. The
description of the kernel is the presentation of the universal
Chevalley group by the relations (A), (B) and (C) in rank at least
two, and (A), (B′) and (C) in rank one, of
Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Theorem 8(b), printed pp. 43–45 (PDF pp. 56–58). Injectivity of `typeATorusQuotientProjection`, the hypothesis
`hTor`, is the injectivity part of that presentation in the type A
coordinates used here; it is supplied as a hypothesis and is not proved
in this file. [DOI 10.1090/ulect/066](https://doi.org/10.1090/ulect/066)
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
