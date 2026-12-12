# Finite propagation in the Cartan radius

`CasimirForm.cartanTubeL2` is the closed submodule of \(L^2(G,\mu)\) given by
the intersection of the kernels of cutoff multipliers at radii
\(r+\varepsilon_n\), where \(\varepsilon_n=1/(n+1)\). For \(r\geq0\),
`mem_cartanTubeL2_iff` identifies this submodule with the classes that
vanish almost everywhere off the Cartan tube of radius \(r\). Countability
allows the pointwise cutoff implications to hold on a single conull set.

The wave acts on a dense common invariant domain of skew-symmetric
first-order operators indexed by the sum-of-squares directions. The domain
is assumed to satisfy the product rule for the moving cutoff. For an
initial vector and first derivatives in the radius-\(r\) submodule,
`wave_mem_cartanTubeL2` gives a displacement in the radius-\(r+|t|\)
submodule.

For \(t\geq0\), the product rule on the closed joint graph supplies the
weighted velocity used in `localizedEnergy_eq_zero`. The Cartan flux
estimate bounds the absolute flux by the energy with the cutoff slope as
weight. The initial localized energy is zero because the initial velocity
vanishes and the cutoff is zero on the initial tube. Each cutoff therefore
forces almost-everywhere vanishing of the displacement wherever the cutoff
is positive. Shrinking \(\varepsilon_n\) to zero gives the stated radius.
Evenness gives the result for negative times.

For a continuous compactly supported time profile supported in
\([-T,T]\), `average_mem_cartanTubeL2` gives the radius-\(r+T\)
submodule. Each cutoff at this radius annihilates the integrand and
commutes with its Bochner integral.
