# Continuous lift of a complex place to the adelic cover

The adelic Kazhdan–Patterson cover formed with the Weil Hilbert pairing
admits a continuous homomorphic lift of insertion at a complex place.
`KPComplexPlaceAdelicSplittingStatement` assumes the torus-defect
formula at that place, a compatible topological group structure on
the cover, and an adelic projection that is a local homeomorphism.

The torus-defect formula makes the complex-place kernel character
trivial by `kpComplexPlaceKernelCharacter`. The local section
`WeilHilbertSymbol.kpComplexPlaceSplitting` then lifts the entire
complex factor. Its image under the local embedding has the prescribed
component at the chosen place and identity components elsewhere.

Small \(n\)-th powers fill a neighborhood of the identity in
\(\mathrm{GL}_r(\mathbb C)\). Since the kernel of the adelic projection
is central and killed by \(n\), `continuous_lift_of_isLocalHomeomorph`
makes this homomorphic lift continuous.

Kazhdan and Patterson describe the split complex factor in §0.1,
p. 42, and assemble the adelic cover with continuous local injections
in §0.2, pp. 49–50. Section II.1, p. 107, gives the finite covering
property. [*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
