# The rational lift on unipotent and diagonal matrices in the rank-two Weil cover

This module describes the rational lift `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 …` on unipotent and diagonal matrices through families of local lifts.

- `hom_ext_of_right` and `field_nsmul_surjective'`: two homomorphisms from an `n`-divisible group into the adelic cover with the same projections coincide.
- `localFamily` is the family of local lifts of a rational parameter along local homomorphisms that map the integers into the lifted levels at the tame places. It defines an element of the restricted product of the local covers. `upperFamily` and `lowerFamily` are the families of canonical unipotent lifts.
- `weylRat` is the rational Weyl word `u(a) ū(-a⁻¹) u(a)`, and `weylRat_mul` shows `W(-c) W(1) = diag(c, c⁻¹)` over `K`. `weylFamily` and `diagFamily` are the families of local Weyl words and of local lifts `f_v(c) = W(-c) W(1)` of `diag(c, c⁻¹)`.
- `rationalLift_right_apply`: the rational lift lies over the image of the rational matrix at each place.
- `coverMap_upperFamily`, `coverMap_lowerFamily`, `coverMap_weylFamily` and `coverMap_diagFamily`: the rational lift of a unipotent matrix, of a Weyl word and of `diag(c, c⁻¹)` is the image under the covering map of the corresponding family of local lifts.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
