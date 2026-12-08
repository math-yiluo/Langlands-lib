# Continuation of the complex adjacent pair integral

`ComplexAdjacentUnnormalizedContinuationStatement` compares an unnormalized
adjacent swap of complex singleton blocks with the unnormalized rank-two swap
on their pair slice. The two presentations use the same additive Haar measure.
For \(f\) in the ambient induction at \(s\), the slice is \(u\mapsto f(E(u)k)\).
The compact evaluations of the ambient and rank-two numerators agree after
multiplying each by the denominator of the other, at its own parameter.

The two convergence regions share an open chamber because the shift of the
pair parameters is common to both entries and cancels in their difference.
On this chamber `pairSlice_adjacentSwap_integral` gives equality of the
operator values. Multiplying by the two denominators gives the numerator
identity there.

`weighted_pairSlice_num_eq_of_nonempty_open` fixes the compact input and
continues weighted numerator evaluations by the identity theorem for entire
functions on the parameter space. The pair parameter map is affine, so the
rank-two numerator evaluation is entire in the ambient parameter.
`pairSlice_changeExponents` identifies the compact restriction of the
transported slice with the original restriction, keeping its compact input
fixed as the parameter varies.

The comparison uses the unnormalized intertwining integrals and their
continuation in Mœglin–Waldspurger, §I.1. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
