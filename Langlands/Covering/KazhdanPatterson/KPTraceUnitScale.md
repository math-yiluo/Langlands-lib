# Normalizing the central averages of unit elements

`kpTraceUnitScale` takes the reciprocal of the Haar volume of the central
part of the support subgroup. For a compact open subgroup this volume is
finite and positive, since the centre is closed and the intersection is an
open neighbourhood of the identity in the centre.

For the ordinary integral indicator, suppose the character is trivial on
the central part of the integral level. For the covering unit at a tame
place, suppose the character restricts to the prescribed coefficient
character and is trivial on the central part of the lifted level. In
both cases the weighted integrand at the identity is the indicator of
the central part of the support subgroup. On the cover this subgroup of
support is the full inverse image of the linear level. The projection is
proper by its finite kernel and local homeomorphism property. Dividing a
central element over the linear level by its coefficient places it in the
lifted level, so the two coefficient factors cancel in the integrand.

Thus `kpTraceLinearTailUnit_scale` and `kpTraceTailUnit_scale` give positive
multipliers of the central measures making the averages equal to one at
the identity. If the original average is already one the multiplier is one.
This allows the same rescalings on the functions by `kpTrace_centerAverage_rescale`.
