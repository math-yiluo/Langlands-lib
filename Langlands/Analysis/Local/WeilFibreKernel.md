# The kernel of a quotient fibration

For `IsWeilFibration` and any system of lifts $l$ of the scalar base,
`IsWeilFibration.kernel` assigns to $b$ the pushforward of the compatible
measure on $R_{l(b)}\backslash J$ under the inclusion into $T\backslash G$.
Applying `exists_lintegral` to indicators shows that this kernel is measurable,
that every representative computes its value, and that composing it with the
base measure gives the ambient quotient measure. No measurability assumption
on $l$ is needed.

Each fibre measure is finite on compact sets by regularity and compactness
of preimages under the inclusion. Since the ambient quotient is sigma-compact,
this makes the kernel s-finite. `integral_formula` applies the Bochner theorem
for compositions of kernels to give integrability of the fibre integral and
equality of the iterated and ambient integrals for a measurable integrable
complex function. For continuous compactly supported functions,
`integral_formula_compact` also proves integrability on every fibre. The
support there is contained in the compact preimage of the ambient support.

This applies the measurable disintegration of `WeilQuotientFibration` to
complex test functions, as needed for orbital integrals on the similitude
products of Kottwitz (1986, §4, pp. 249–250) and Clozel (1990, §6.1,
pp. 282–285).
