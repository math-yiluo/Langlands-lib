# Finiteness in the proper Levi sum

`ProperFinitenessStatement` concerns the two indices in the proper part of
Mœglin–Waldspurger X.5.1, pp. 1204–1205. This is a derived geometric lemma
for `ProperFamily`. Each index in $\kappa$ represents a rational conjugacy
class of proper Levi images. At a fixed index the second sum runs through
twisted normalizer classes with nonzero determinant on the quotient of the
height space.

For every such family $R$, the type $\kappa$ is finite. Given
`LeviWeylCountStatement`, each `RegularClass (R.levi l)` is finite as well.
Thus the `Fintype` arguments of the sums can be supplied by `Fintype.ofFinite`
after choosing these finiteness proofs. This also applies when a twisted
normalizer is empty. Neither conclusion concerns the dimension of a selected
Hilbert subspace or the number of infinitesimal or Hecke characters.
