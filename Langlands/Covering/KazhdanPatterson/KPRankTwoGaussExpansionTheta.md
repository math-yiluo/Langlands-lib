# The terms of the rank-two Whittaker expression and their invariance

This module names the terms of the finite Whittaker coefficient `kpRankTwoFiniteWhittakerCoefficient` that the proof of Theorem II.3.3 evaluates.

- `jacquetFactor D P ψ μ y t γ v` is the local integral `kpRankTwoWhittakerLocalJacquetIntegral` at the finite place `v` for the term indexed by `γ`.
- `infWeight D P y γ` is the archimedean weight `∏_w (ω_* μ)_w(y(γ)_w)`.
- `theta D P ψ μ y t γ` is `infWeight γ` times the infinite product over the finite places of `jacquetFactor γ v`. The finite Whittaker coefficient is the inverse Euler product of `χ` at `1` times the sum of `theta` over the representatives of the quotient by the rational power center.
- `jacquetFactor_mul` and `infWeight_mul`: under right translation by a rational point `q` of the inducing torus, the factors transform by `scaleFactor`.
- `theta_mul`: if the Jacquet factors of `γ` are multipliable, those of `γ q` are multipliable and `theta (γ q) = theta γ`. The scale factors multiply to one by `finprod_scaleFactor`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
