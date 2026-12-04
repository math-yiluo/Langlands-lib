# Highest-weight uniqueness for the Harris unitary Lie algebra

The complexified Lie algebra of the real unitary group of a Harris datum is the product \(L=\prod_{i\in I}\mathfrak{gl}_n(\mathbb C)\) (`HarrisUnitaryLieAlgebra n I`, from `UnitaryArchimedeanCoefficient`). That module defines a highest weight vector of weight \(\kappa\colon I\to\mathbb Z^n\) for a representation \(\xi\) of \(L\) (`IsHarrisUnitaryHighestWeight ξ κ`): a nonzero \(w\) killed by every \(X\) whose components are strictly upper triangular, on which every \(X\) with diagonal components acts by \(\sum_{i}\sum_{k}\kappa_i(k)X_{i,kk}\). This module proves that two irreducible representations with highest weight vectors of the same weight \(\kappa\) are isomorphic.

## Declarations

In the namespace `Langlands.Shimura`.

- `exists_equiv_of_harrisUnitaryHighestWeight`: let \(\rho\) on \(V\) and \(\sigma\) on \(W\) be irreducible representations of `HarrisUnitaryLieAlgebra n I` (`IsIrreducibleLieRepresentation`), with \(I\) finite, and suppose both satisfy `IsHarrisUnitaryHighestWeight` for the same \(\kappa\). Then there is a linear isomorphism \(e\colon V\to W\) with \(e(\rho(X)v)=\sigma(X)e(v)\) for all \(X\) and \(v\).

The Lie algebra \(L\) is finite-dimensional, since \(I\) is finite. The representation spaces \(V\) and \(W\) may be infinite-dimensional: the theorem assumes no finite-dimensionality of them.

## Proof

The theorem `exists_intertwiner_of_matching_highest_vectors` of `HighestWeightCyclicIntertwiner` is applied with the following data.

- Grading element. \(H\) has every component equal to \(\mathrm{diag}(0,-1,\dots,-(n-1))\). For the matrix unit \(E^{(j)}_{pq}\) in the factor \(j\), \([H,E^{(j)}_{pq}]=(q-p)E^{(j)}_{pq}\).
- Ordered basis. The matrix units of all factors form a basis of \(L\) (`Kostant.glBasis` from `Kostant.Center`, transported along the identification of \(L\) with the product of matrix algebras). Sorting it by the height \(q-p\) (`Tuple.sort`) gives a basis with monotone grades. Lowering directions (\(p>q\)) come first and raising directions (\(p<q\)) last.
- Nonnegative grades. A unit with \(p<q\) is strictly upper triangular, so it kills both highest weight vectors (common scalar \(0\)). A unit with \(p=q\) is diagonal and acts on both vectors by the same scalar \(\kappa_j(p)\). The grading element \(H\) is diagonal, so both vectors are eigenvectors with the same eigenvalue \(-\sum_j\sum_p p\,\kappa_j(p)\).

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`.

- (3.6)–(3.7), printed p. 109: the coefficient system of \(\mathrm{GL}(n,\mathbb C)\times\mathrm{GL}(n,\mathbb C)\) at a complex place is defined as the irreducible finite-dimensional representation of a given highest weight.
- §3.3, before Lemma 3.9, printed pp. 117–118: Clozel computes the highest weight \(\nu=\mu-\delta\) of the rational representation of the real unitary group \(U(\mathbb R)\), whose complexification is \(\mathrm{GL}(n,\mathbb C)\), attached to the L-packet, and Lemma 3.9 as printed tensors with the representation of highest weight \(\nu\).

The Library does not use the printed weight \(\nu\). It specifies the coefficient system of the Harris unitary group through `IsHarrisUnitaryHighestWeight` with the weight `clozelCoefficientWeight`, whose component at \(\tau\) is \(-w_0\,\mathrm{wt}_{\Phi\tau}\): the coefficient system is the contragredient of the representation of highest weight \(\mathrm{wt}_{\Phi\tau}\). The section "Which coefficient system" of `UnitaryArchimedeanCoefficient` explains why, through Wigner's lemma, and checks the sign on \(U(1)\). This module shows that a specification by highest weight, in particular this one, determines the Lie algebra representation up to isomorphism. The grading by \(q-p\) is the height of the root \(e_p-e_q\) for the upper triangular Borel subalgebra.
