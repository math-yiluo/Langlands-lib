# Scalar descent of the adelic action

`SimilitudeTensorTest.exists_finiteFactor` expresses the finite part of an
adelic tensor as a compactly supported continuous function invariant under
left and right multiplication by the specified finite level. It applies the
finite Schwartz tensor construction with the prescribed local subgroups.

`similitudeIntegratedAction_eq_zero_of_scalar` inserts the two finite and
archimedean integrations into a quotient matrix coefficient. The resulting
continuous scalar weight is constant on the fibres of the chart's torus
map. For a scalar in the kernel, a central positive-principal completion
acts trivially on the quotient and its finite component translates the
finite integral without changing the level-invariant factor or Haar
measure. Thus the scalar weight descends to a continuous function on the
torus and is annihilated by the assumed scalar integral identity. Taking
the coefficient against the value of the integrated operator makes the
operator vanish.

This is the level-wise scalar separation used in Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*,
§6, pp. 528–529. The proof uses the actual adelic quotient action and its
Haar measures.
