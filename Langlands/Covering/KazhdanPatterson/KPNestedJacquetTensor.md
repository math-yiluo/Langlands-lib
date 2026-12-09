# Jacquet modules of the factors of a metaplectic tensor product

Let \(\tau\) be a metaplectic tensor product of irreducible genuine representations \(\pi_i\) on the
covered Levi of a block shape \(B\), and let \(S\) be a refinement of \(B\).

## Main result

`kpNestedJacquet_isGenuineMetaplecticTensorProduct`: assume

- (`hfac`, `KPTensorFactorsFor`) that the weak classes of the factors of a metaplectic tensor
  product are determined by the representation;
- (`hmap`, `hcochain`) a comparison datum for every block shape, with trivial cochain;
- that the refined Jacquet module \(r_S(\tau)\) has length equal to the product of the lengths of the
  normalized Jacquet modules \(r_{S_i}(\pi_i)\) (the length formula of Kaplan, Lapid and Zou,
  Proposition 5.1, p. 1068, available in the Library as `kpMetaplecticTensorJacquetLength`);
- that \(r_S(\tau)\) is isomorphic to a metaplectic tensor product \(X\) of irreducible letters
  \(\lambda_k\).

Then for each block \(i\) and every comparison datum of \(S_i\), \(r_{S_i}(\pi_i)\) is a metaplectic
tensor product of the letters \(\lambda_k\) in the subblocks of \(i\).

## Proof

1. \(X\) is irreducible, hence nonzero, so the given isomorphism supplies a nonzero map from the
   refined Jacquet module \(r_S(\tau)\) to \(X\).
2. From this map, the Library theorem
   `exists_isGenuineMetaplecticTensorProduct_of_refinedCoveredJacquet_quotient` realizes \(X\) as a
   metaplectic tensor product of an alternative family \(\alpha'\) of fine factors, and gives for each
   block \(i\) a subquotient \(Z_i\) of \(r_{S_i}(\pi_i)\) that is a metaplectic tensor product of the
   members of \(\alpha'\) in the subblocks of \(i\).
3. Since \(r_S(\tau)\cong X\) is irreducible, the product of the lengths is \(1\) in
   \(\mathbb N_\infty\), so every \(r_{S_i}(\pi_i)\) has length one (`enat_eq_one_of_prod_eq_one`) and is
   irreducible; hence \(Z_i\) is isomorphic to \(r_{S_i}(\pi_i)\)
   (`CuspidalInductionConstituent.nonempty_equiv_of_isSubquotient`).
4. \(X\) now has two presentations, with factors \(\alpha'\) and \(\lambda\). By `hfac` their weak
   classes agree, and `kpWeakClassOf_eq_iff` makes the corresponding factors weakly equivalent.
   `IsGenuineMetaplecticTensorProduct.of_block_weakEquivalences` replaces \(\alpha'\) by the prescribed
   letters \(\lambda_k\) in block \(i\), and `isGenuineMetaplecticTensorProduct_iff_of_comparison`
   passes to the given comparison datum of \(S_i\).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §4 and Proposition 5.1 (p. 1068).
