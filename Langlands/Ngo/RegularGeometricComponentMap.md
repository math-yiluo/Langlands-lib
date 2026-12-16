# The homomorphism of geometric component groups

For a Lie point over a field extension \(K/k\), let \(Z_K\) be the
pulled-back centre and \(I_x\) the stabilizer. When both are smooth and
affine, `IdentityComponent.geometricComponentMap` applies to the canonical
map \(Z_K\to I_x\). Its source and target are the geometric component
groups defined using the chosen algebraic closure of \(K\).

`RegularGeometricComponentMapStatement` compares this homomorphism with
`centerToFibreComponents` at the extended point. `geometricTestMap` is
the map on test schemes from that field extension. The comparison uses
the two canonical isomorphisms from iterated to direct pullback, one for
the centre and one for the stabilizer. This equality holds without a
regularity assumption. The statement also gives surjectivity when the
geometric fibre has dimension the rank of a split pinning over the
closure and the characteristic satisfies `GoodCharacteristic` there.

This is the smooth affine component group interpretation of Ngô, *Le
lemme fondamental pour les algèbres de Lie*, §2.3, Corollaire 2.3.2,
p. 32. The underlying scheme component formulation in
`RegularCentralizerComponentsStatement` works without these smoothness
assumptions.
