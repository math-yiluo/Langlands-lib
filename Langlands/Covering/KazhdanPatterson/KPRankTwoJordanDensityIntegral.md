# Integrability after averaging on norm-one idèles

`jordanMellinKernel` is the function on the real log coordinate and the
norm-one idèles given by

$$
(s,u) \longmapsto e^s \chi(u)f(\mathrm{splitIdele}(s)u).
$$

Integrating in $u$ gives `jordanMellinDensity`. For continuous $\chi$ and
continuous compactly supported $f$, the restriction to $s\ge a$ is supported
on the inverse image of `isCompact_jordanIdeleSlice` under the logarithmic
chart. This set is compact. Integrability of the restricted kernel therefore
gives integrability of its inner integral on the upper half-line.

Assume also `JordanTranslationBound` and a unitary character trivial on
principal idèles but nontrivial on the norm-one group. Normalize the latter
measure to give principal idèles covolume one. On a sufficiently low
half-line the density is dominated in norm by $Ce^{s/[F:\mathbb Q]}$ by
`eventually_jordanMellinDensity_le`. Continuity of the kernel gives strong
measurability of the inner integral. The exponential majorant is integrable
on this half-line, so `integrable_jordanMellinDensity` gives absolute
integrability on the whole log axis after integration in $u$.
