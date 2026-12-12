# Nonvanishing of the scalar opposite integral

The main theorem of the module is

- `TemperedOpposite.temperedOppositeNonvanishing_of_majorant (R) (hB)`: if
  `OppositeRadicalXiMajorantStatement R` holds, then `TemperedOppositeNonvanishingStatement R`
  holds, at the universes `u`, `v`, `w` of the latter.

That is: for `G` of inner type, open-chamber Langlands data `(P, σ, ν)` (`σ` irreducible
tempered, `Re ν` positive on the positive roots) and a Haar measure `μ` on the opposite unipotent
radical `N̄`, there are a smooth vector `F` of the normalized induction whose class lies in the
Harish-Chandra space (here the `K`-finite vectors) and a `K ∩ M`-finite vector `z` of the
inducing space with
`∫_{N̄} ⟪z, F(n̄)⟫ dμ(n̄) ≠ 0`. The majorant hypothesis makes these integrals absolutely
convergent; it is used only through `integrable_inner_apply_mul` (module
`TemperedOppositeRepresenting`).

## Proof

Let `represent` be the comparison map from Harish-Chandra vectors to smooth vectors of the
normalized induction (`normalizedInductionSmoothComparison`), compatible with the embedding and
with the action of `K`. Write `k(g)` for the `K`-component in the decomposition `G = K Z_G(A) N`.

1. **A vector with nonzero value at `1`** (`exists_represent_one_ne_zero`). The space of the
   normalized induction is nonzero (`exists_ne_zero_normalizedInductionSpace`: a nonzero
   continuous covariant section of the compact picture exists by
   `Archimedean.exists_compactFiniteCovariantSection`). The Harish-Chandra space is dense
   (`dense_harishChandraSpace`), so it contains a nonzero `x`; its representative does not vanish
   on `K` (`eq_zero_of_apply_compact_eq_zero`), and translating by an element of `K` gives a
   Harish-Chandra vector `x₀` whose representative `F₀` has `z := F₀(1) ≠ 0`. The value `z` is
   `K ∩ M`-finite (`valueSpace_le_leviFinite`).
2. **The scalar function.** `a(n̄) = ⟪z, F₀(n̄)⟫` is continuous on `N̄`, `μ`-integrable by the
   majorant, and `Re a(1) = ‖z‖² > 0`. Haar measure on `N̄` is regular
   (`MeasureTheory.Measure.regular_of_isMulLeftInvariant`; `N̄` is closed in `G`, hence locally
   compact and second countable).
3. **A separating multiplier.** The map `n̄ ↦ n̄ Z_G(A) N` from `N̄` to the compact Hausdorff space
   `G ⧸ Z_G(A) N` is continuous and injective (`injective_mk_coverNbar`, module
   `TemperedOppositeMultipliers`), so `exists_integral_comp_mul_pos` (module
   `TemperedOppositeSeparation`) gives a continuous real `h` on `G ⧸ Z_G(A) N` with
   `∫ h(n̄ Z_G(A) N) Re a(n̄) dμ > 0`. The function `φ = quotientLift h` on `K` is right
   `K ∩ M`-invariant with `φ(k(g)) = h(g Z_G(A) N)`, so `I(φ) := ∫ φ(k(n̄)) a(n̄) dμ` has
   `Re I(φ) > 0`.
4. **A left-finite multiplier.** By `norm_integral_compactPart_sub_le`,
   `|I(ψ) - I(φ)| ≤ ‖ψ - φ‖_∞ ∫ |a| dμ` for continuous right invariant `ψ`. Choosing `ψ`
   right invariant, with finite-dimensional span of left translates and
   `‖ψ - φ‖_∞ < Re I(φ) / (∫ |a| dμ + 1)` (`exists_finite_compactInvariant_near`) gives
   `I(ψ) ≠ 0`.
5. **The vector `ψ · x₀`.** Multiplication by `ψ` (`ParabolicPair.inductionMul`) maps the
   Harish-Chandra vector `x₀` to a Harish-Chandra vector `y`
   (`inductionMul_mem_harishChandraSpace`: the `K`-translates of `ψ · x₀` are products of
   `K`-translates of `ψ` and of `x₀`, by
   `ParabolicPair.normalizedInductionRep_compact_inductionMul`, and the normalized induction is
   admissible, `ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible`, so Harish-Chandra
   vectors are the `K`-finite vectors). Its representative is `F(g) = ψ(k(g)) F₀(g)`
   (`represent_apply_of_eq_inductionMul`), hence `∫ ⟪z, F(n̄)⟫ dμ = I(ψ) ≠ 0`.

## Origin

Wallach, *Real Reductive Groups I* (1988), Lemma 5.3.1(2), printed pp. 144–145, and Borel and
Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
second edition (2000), IV.4.4(2), printed p. 84, prove the nonvanishing after the convergence
of the scalar integrals (Wallach 1988, Theorem 4.5.6, printed p. 129; Borel–Wallach 2000, IV.4.2,
printed p. 84), by choosing `F` concentrated near the identity of the open cell `N̄ M A N`. The
implemented proof keeps one vector `F₀` and varies a right `K ∩ M`-invariant multiplier instead:
injectivity of `N̄ → G ⧸ Z_G(A) N` replaces the open cell, and the uniform density of left-finite
right invariant functions replaces the smoothing of a compactly supported section.
