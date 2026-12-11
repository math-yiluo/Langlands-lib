# Vanishing of the local Jacquet factors under a translation

`jacquetFactor_eq_zero_of_translate`: let `v` be a finite place, `y₀` an element of the completion with `ψ_v(y₀) ≠ 1`, and suppose that `u_v(y₀ t₁ / t₀)` lies in the local level. Then the Jacquet factor at `v` of every term vanishes. By `jacquet_integrand_eq` and the right invariance of the section under the level, the translation `x ↦ x + y₀` multiplies the integrand by `ψ_v(-y₀) ≠ 1`, and the Haar measure is translation invariant (`integral_add_right_eq_self`).

In the proof of Theorem II.3.3 this gives the case where `X` does not satisfy the argument condition `IsKPRankTwoGaussArgument`: the whole Whittaker expression is zero.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
