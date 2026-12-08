# Tensor contraction for nested Jacquet integrals

`pairTensorContractRight` applies a form to the second vector in a pure
tensor \(v\otimes w\) and returns \(\ell(w)v\). `pairTensorContractLeft`
applies the first form and returns \(\ell(v)w\). Both use the equivalence
between the two-slot tensor carrier and the binary tensor product.
Tensor induction then identifies a product functional with the
corresponding contraction followed by the remaining form.

The two `hasLeviJacquetIntegral_pairTensorContract` lemmas apply the stable
integral relation to the contracted vector. An outer kernel value appears
as a fixed scalar on an inner slice, so multiplying by it keeps the
stabilizing thresholds. These are linear algebra and integration steps for
the Jacquet integral of Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984),
p. 72, (0.2).
