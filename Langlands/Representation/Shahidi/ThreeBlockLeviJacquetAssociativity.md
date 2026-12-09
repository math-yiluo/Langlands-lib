# Associativity of normalized Levi-stabilized Jacquet functionals

`leviJacquetRegrouping` identifies the two bracketings of three normalized factors over a p-adic field. It specializes `threeBlockJacquetRegrouping` to the canonical topological realization and uses entry-preserving reindexing at the total rank.

`leviJacquetRegrouping_integrands` compares the two nested scalar Jacquet integrands at coordinates related by `threeBlockJacquetChange`. The scalar section evaluations agree by `threeBlockJacquetRegrouping_scalar`. Each inner determinant norm is one by `determinantNorm_twoBlockCellPoint`. The character kernels multiply to the same value by `threeBlockJacquetChange_kernels`.

`nestedLeviJacquetFunctional_eq` assumes that the factors have Whittaker type, the inducing forms are nonzero, and the inner and outer forms have the indicated Levi-stabilized Jacquet integrals. All four rectangular measures come from the same field Haar measure. The theorem identifies the left-associated normalized Whittaker form with the right-associated form pulled back by `leviJacquetRegrouping`. The proof applies `nestedLeviJacquetFunctional_eq_of_integrands`, which uses a compact joint-integrable test, stable Fubini, and multiplicity one.

The evaluation follows the block induction in stages of Shahidi, *On Certain L-Functions*, American Journal of Mathematics 103 (1981), printed pp. 338–340. The two-block cell evaluations use the coordinate convention of Shahidi, *Fourier Transforms of Intertwining Operators and Plancherel Measures for GL(n)*, American Journal of Mathematics 106 (1984), printed p. 72, equation (0.2).
