# Diagonal membership in a minimal split chart

This is an internal geometric step for the split rank-one calculations of AGIKMS v3, Theorem 1.8.1 and §2. It applies to the `SplitRadical` charts with minimal parabolic pair and with the Weyl element equal to the given representative. It uses no inducing representation.

For the root selected by the chart, `rootSpace_eq` and `opposite_rootSpace_eq` identify the two nilradicals. On the kernel of the root both unipotents act trivially by the adjoint action. Indeed their logarithms commute with each element of the kernel by the defining root equation. For the lower unipotent we use the Weyl conjugation in `conjugate_mem`. The three-factor identity in the special linear group now shows that the diagonal times the Weyl element fixes the kernel. Setting the unit equal to one removes the Weyl element.

On the chart axis the diagonal commutes with the whole one-parameter subgroup. Differentiating gives commutation with the axis itself. The root evaluates to two there, so every split element is a sum of an element of the kernel and a multiple of the axis. This gives `diagonal_mem_levi` for all units. For norm-one units the diagonal matrix is unitary and its image lies in the maximal compact subgroup. Every continuous real character on the Levi has square one on that intersection, giving `diagonal_mem_zero`.

`leviDiagonal` packages the diagonal as a homomorphism from the field units to the full Levi using multiplication of diagonal matrices. `unitDiagonal` takes norm-one units into the zero Levi. It commutes with inversion by the inverse law for `leviDiagonal`.
