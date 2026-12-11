# Rearrangements of sums over quotients and fibres

This module contains the summation lemmas that assemble Theorem II.3.3 of Kazhdan–Patterson from the local computations. They concern a commutative group `G` with subgroups `P ≤ Q` and complex-valued families.

- `bijective_quotientProd`: `G ⧸ P` is in bijection with `(G ⧸ Q) × (Q ⧸ P)`, through chosen representatives.
- `tsum_quotient_eq_relIndex_mul`: the sum over `G ⧸ P` of a function of the representatives that is invariant under right translation by `Q` is the relative index `P.relIndex Q` times the sum over `G ⧸ Q`. `summable_norm_quotient` transports absolute summability.
- `hasProd_of_divisor`: an Euler product, in the sense of `DivisorEulerProduct`, whose divisor coefficients are the values of a family indexed injectively by divisors and that vanish off its range has as product the sum of that family.
- `tsum_fiberwise_of_summable_norm`: fibrewise summation of an absolutely summable family.
- `tsum_quotient_eq_relIndex_mul_tsum`: let `Θ` be invariant under `Q`, vanish off the image of a map `π : C → G ⧸ Q`, and over each point of the image be the sum of an absolutely summable family `term` over the fibre of `π`. Then the sum of `Θ` over `G ⧸ P` is `P.relIndex Q` times the sum of `term` over `C`.

In the proof of Theorem II.3.3, `G` is the group of rational diagonal tuples, `Q` the rational points of the inducing torus, `P` the rational power center, and `C` the classes of the Gauss sum series.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
