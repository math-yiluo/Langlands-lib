# Finite orbit cones and symmetries multiply

`tensorInvariant` proves that a product homeomorphism preserves a tensor
distribution whenever both homeomorphisms preserve the corresponding
factors. Decompose an arbitrary test into a finite sum of pure tensors.
Pullback of a pure tensor acts separately on its two entries, so the two
invariance equalities apply term by term.

`tensorFiber` uses the product action and concatenates the two invariant
maps. Injectivity of `Fin.appendEquiv` identifies the new fiber with the
product of the two fibers. Products of the finite sets of representatives
cover this fiber because the product orbit is the product of the orbits.
Use the tensor of the two distributions at each such representative. The
four combinations of regular and lower terms occur in `tensorGermData`.
The support identity `supportTensor` and the formula for closure of a
product give both support inclusions. Invariance follows from
`tensorInvariant` and homogeneity is part of the expansion.

Finally take the product of the two linear lifts. The chart identities
hold on the intersection of the neighborhoods pulled back by the two
projections. The orthogonal sum is preserved term by term, and
`tensorInvariant` gives invariance on every regular pair.
