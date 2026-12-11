# The inducing torus in the rank-two Weil cover

`exists_separating` shows, for the cover `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 …`, that at a finite place `v` outside `S` an element over the diagonal torus that does not lie in the local inducing torus has a nontrivial commutator with the lift of some integral diagonal element. The proof uses the torus commutator formula `torus_commutator` and the nondegeneracy of the tame symbol `mem_exponentMod_ker_of_pairing` from `KPRankTwoGaussExpansionLocalCover`.

Combined with `section_eq_zero_of_separating` of `KPRankTwoGaussExpansionLocalSections`, this gives the vanishing of the test sections outside the local inducing torus at the places outside `S`, the local form of the support statement used in Lemma II.3.4 b) of Kazhdan–Patterson.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
