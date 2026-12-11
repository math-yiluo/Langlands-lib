# The local weights `(ω_* μ)_v` of the rank-two Whittaker calculation

This module collects the properties of `kpRankTwoWhittakerLocalWeight D S hB ωStar v`, the local component of `ω_* δ_B^{1/2}` on the local inducing torus `kpRankTwoWhittakerLocalTorus D S v`, extended by zero, for an arbitrary cocycle datum `D`. These are the factors `(ω_* μ)_v` of Lemma II.3.4 of Kazhdan–Patterson.

- `mem_localTorus_iff`, `mem_coordinates_inr`, `mem_coordinates_inl_of_mem` and `mem_coordinates_inl_of_not_mem` describe membership in the local inducing torus by the coordinates of the diagonal matrix below an element. `inl_mem_localTorus`: the central elements belong to it.
- `weight_of_mem` and `weight_of_not_mem` evaluate the weight on and off the torus. `weight_mul_of_mem_left` and `weight_mul_of_mem_right` give its multiplicativity, and `weight_ne_zero_iff` characterizes its support.
- `borelHalfModulus_eq_one_of_projection`, `weight_inl` and `weight_inl_mul`: on central coefficients the weight is the genuine character.
- `localEmbedding_decEq` shows that the local embedding does not depend on the decidable equality used to build it. `localTorus_le_preimage` places the local torus in the preimage of the Borel subgroup.
- `weight_eq_one_of_mem_liftedLevel`: at a finite place outside `S` the weight is one on the lifted level.
- `blockUnipotent_one_one` and `projection_of_mem_localUnipotent`: elements of the lifted local unipotent subgroup lie over upper unipotent matrices.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
