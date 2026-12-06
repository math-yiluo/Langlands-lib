# Disintegration of Haar quotient measures in stages

Let \(G\) be a second-countable locally compact Hausdorff group with
closed subgroups \(Z\leq H\). The groups and quotients carry their Borel
structures. The ambient and subgroup measures are finite on compact
sets, the subgroup measures are right invariant, and the measure on
\(H\) is s-finite. Use compatible Weil measures on \(Z\backslash G\),
\(H\backslash G\), and \((Z\cap H)\backslash H\).

The map `relativeLeftQuotientMap` sends the class of \(h\) in
\((Z\cap H)\backslash H\) to \(Zhg\) in the fiber over \(Hg\).
The module constructs the fiber measures by weighting the Weil kernel
on the cosets of \(H\) with a finite-valued measurable normalizing
function for \(Z\) and projecting to \(Z\backslash G\).
When the measure on \(Z\cap H\) transports to the one on \(Z\) under
inclusion, each fiber measure is the image of the intermediate
quotient measure. Integrating the fiber measures against the measure
on \(H\backslash G\) gives the measure on \(Z\backslash G\).

This is the measure disintegration underlying integration in stages for
orbital integrals. The proof uses `orbitKernel_comp` to integrate along
the cosets of \(H\) and `IsCompatible.eq_map_withDensity` to recognize
both quotient measures. Pullback along \(h\mapsto hg\) preserves the
normalizing condition by the equality of the subgroup measures.
The integral formulas use positivity of the \(Z\)-measure on nonempty
open sets to obtain the normalizing function. For a measurable
nonnegative integrand, integration against the composite measure gives
the iterated integral. For a strongly measurable integrand with values
in a normed additive group, applying this to its extended norm gives
the absolute convergence criterion. The Bochner formula is for a
strongly measurable integrable function with values in a real normed
space and an s-finite outer measure. It follows from
`Kernel.integral_comp` and change of variables. In each formula the
outer function takes the corresponding fiber integral at \(Hg\).
The intermediate quotient may have infinite total measure.
