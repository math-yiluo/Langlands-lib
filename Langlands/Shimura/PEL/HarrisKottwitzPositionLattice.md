# The matrix order as a lattice for the Hodge test

`lattice_of_test_coset` derives the lattice condition of `HarrisKottwitzRegularVirtualOccurrence` from the Hodge double coset. The construction uses the order defined by entrywise integrality in the geometric chart. It is independent of the order and lattice of a moduli datum.

`testOrder` regards this matrix order as a submodule over the integers defined by the extension embedding. The scalar formula in geometric coordinates gives closure under this action. `testOrder_lattice` uses compactness and openness from `KottwitzChartLevelTopologyProof`. A sufficiently small nonzero multiple of a basis lies in the open order and spans over the field. Its integral span is open by continuity of the coordinate functions. Compactness then gives finite generation by the finite covering argument `compact_span_sup_fg` of `LatticeTopologyProof`.

Arithmetic Frobenius preserves the order in both directions. Indeed, geometric Frobenius on the entries undoes the change of coefficients up to a permutation of the labels and preserves integrality. For an integral point \(b\) and any order element \(x\), the inverse Frobenius image of \(xb\) belongs to the order and maps to \(x\) under \(\Phi_b\).

If \(b=y^{-1}\delta\sigma(y)\), right multiplication by \(y^{-1}\) intertwines \(\Phi_b\) with \(\Phi_\delta\). `lattice_of_twisted_integral` takes the image of the order under this linear bijection. Finally the Hodge representative has diagonal entries in the integers and the order is closed under multiplication by the two level elements, giving the required integrality of \(b\).
