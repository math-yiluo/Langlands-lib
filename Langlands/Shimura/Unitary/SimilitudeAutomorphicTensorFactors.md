# Tensor factors of a similitude automorphic realization

`AutomorphicTensorFactors` records an irreducible admissible archimedean
\((\mathfrak g,K)\)-module, an irreducible admissible representation of the
finite adelic group, and a linear isomorphism from their complex tensor
product to the domain of a similitude automorphic forms realization. After
the realization map, the isomorphism intertwines the archimedean centralizer,
the complexified Lie algebra, and the finite adelic group with their actions
on the automorphic forms.

`JointAutomorphicFormsRealization.exists_tensorFactors` constructs this
package for a joint realization of the compact-finite vectors in a
similitude summand. It takes the irreducible admissible archimedean submodule
provided by the joint realization and uses its space of archimedean
intertwiners into the realized space as the finite factor. The finite adelic
action on this multiplicity space comes from postcomposition, since the finite
adelic action commutes with the two archimedean actions.

Tensor evaluation is injective by the density argument in
`SimilitudeAutomorphicFactorization`. Its image is nonzero and jointly stable.
Joint irreducibility then makes the image the entire realized space. The
tensor slice argument in `ArchimedeanFiniteTensorFactors` gives irreducibility
of the finite factor and uses smoothness and finite compact-type
multiplicities at open levels to prove admissibility. For this multiplicity
bound the archimedean action is restricted to the compact subgroup. The
resulting isomorphism retains equivariance for the full archimedean
centralizer and the Lie algebra.
