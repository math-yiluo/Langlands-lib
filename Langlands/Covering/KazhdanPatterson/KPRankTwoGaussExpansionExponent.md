# The absolute exponent of the root-power Hecke character in the Gauss sum expansion

The statement of Theorem II.3.3 gives the values of the character `φ` of the Gauss sum series on `n`-th powers at the places of `S` and at infinity, and its absolute exponent `σ(φ)`. This module derives the absolute value of the root-power Hecke character `χ` from these hypotheses.

- `IsRootPowerRelation φ χ` is the relation of p. 131 of Kazhdan–Patterson: on `n`-th powers, `φ` is `χ⁻¹ |·|^{-n}` at the places of `S` and at infinity.
- `pow_rpow_div'` is an auxiliary identity for real powers.
- `hasAbsoluteExponent_of_rootPower`: if `|χ| = ‖·‖^t` on the idele classes, then `φ` has absolute exponent `(t + n) / n`.
- `exponent_eq`: by uniqueness of the absolute exponent, `t = n (σ(φ) - 1)`.
- `norm_onIdeles_eq`: `|χ(x)| = ‖x‖^{n(σ(φ) - 1)}` for every idele `x`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
