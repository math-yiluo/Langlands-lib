# Proof that the Harish-Chandra majorant gives a nonzero scalar opposite integral

- `temperedOppositeNonvanishingReduction (R) : TemperedOppositeNonvanishingReductionStatement R`
  at the universes `u`, `v`, `w`: `OppositeRadicalXiMajorantStatement R` implies
  `TemperedOppositeNonvanishingStatement R`.

## Proof

The statement unfolds to the implication proved by
`TemperedOpposite.temperedOppositeNonvanishing_of_majorant` (module
`TemperedOppositeNonvanishing`), which is applied directly. That module fixes a Harish-Chandra
vector `F₀` with `z = F₀(1) ≠ 0`, finds a continuous right `K ∩ M`-invariant multiplier `φ` on `K`
with `Re ∫_{N̄} φ(k(n̄)) ⟪z, F₀(n̄)⟫ dn̄ > 0` by separating points of `N̄` in the compact space
`G ⧸ Z_G(A) N`, approximates `φ` uniformly by a left-finite right invariant `ψ`, and takes
`F = ψ · F₀`; the majorant gives the integrability of `n̄ ↦ ⟪z, F₀(n̄)⟫` that makes the
integral depend continuously on the multiplier.

## Origin

Wallach, *Real Reductive Groups I* (1988), Lemma 5.3.1, printed pp. 144–145, and Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
second edition (2000), IV.4.2 and IV.4.4(2), printed p. 84, derive the nonvanishing from the
convergence of the Harish-Chandra majorant on `N̄`; the implemented route differs in the choice of
the vector, as described in `TemperedOppositeNonvanishing.md`.
