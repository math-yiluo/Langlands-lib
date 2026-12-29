# Generic values of sections over the unramified integers

`Langlands.Ngo.UnramifiedSectionFrameStatement` concerns a Kostant orbit
with an integral parameter extending its generic parameter. Assume that
the centralizer on the section is affine and smooth. Write $R$ for the
integers of the inertia fixed field $U$ in a separable closure of the
local field $F$. The map `unramifiedDisc` is induced by the inclusion of
the original integers in $R$. `KostantOrbit.unramifiedSectionIso` identifies
the base change of the section model to $R$ with the single pullback of
the centralizer along the parameter over $R$.

Take any section of this last pullback. Evaluate it in the generic torus
using the model isomorphism, extend coefficients from $U$ to the separable
closure and undo the specified torus comparison. The underlying map to
the centralizer equals the original section projected to the centralizer
and restricted along `unramifiedGenericPoint`. For each outer frame over
$R$, the underlying map to the split group in the restricted frame is
also the restriction of the corresponding map over $R$.

This compatibility is internal to the use of the section model in Ngô
§§3.9 and 8.2.7. It lets one compute the characters of a representative
using a formula for its split group element over the unramified integers.
