# Moduli with prescribed divisors and the fibres of the translates

- `exists_principalDivisor_eq`: when the ring of `S`-integers is a principal ideal domain, every divisor is, outside `S`, the principal divisor of a field unit. It uses `SIntegerPowerDecomposition.exists_principalDivisor_eq_single`.
- `principalDivisor_eq_of_class_eq`: two moduli in the same class modulo `kpGaussModulusUnits` have the same divisor outside `S`.
- `rationalTorus D S σ` is the subgroup `Q` of rational diagonal tuples `q` whose rational lift `σ(diag q)` lies in the adelic inducing torus `H̃_*`.
- `translate_inv_mul`: `γ_{c₁}⁻¹ γ_{c₂} = (c₁ c₂⁻¹, c₁⁻¹ c₂)`.
- `translate_inv_mul_mem`: if two moduli have divisors congruent modulo `n` outside `S`, their translates differ by an element of `Q`. The proof applies `mem_adelicTorus_of_local`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
