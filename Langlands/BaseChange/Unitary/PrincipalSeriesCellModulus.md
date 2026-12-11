# The Haar modulus identity of the Bruhat cells

Let `B` be Borel data `(M, U, P)` of a nonarchimedean, locally compact, Hausdorff, second
countable group `G`, with opposite unipotent subgroup `Ū = B.opposite`.

## Cell subgroups

`BorelData.conjInter W V x` is the subgroup `W ∩ x V x⁻¹`; `mem_conjInter` describes it as
`{h ∈ W | x⁻¹ h x ∈ V}`. It is closed when `W` and `V` are (`isClosed_conjInter`), and a
subgroup normalizing `W` and `V` normalizes it when `x` normalizes `M`
(`le_normalizer_conjInter`). The cell radical `BorelData.cellRadical x = U ∩ x U x⁻¹` of
`PrincipalSeriesBruhatJacquet` is `conjInter U U x`.

## Main result

`BorelData.modulus_mul_leviConj_eq_cellModulus_sq`: assume

* `M` normalizes `Ū` (`hMop`) and `U` has trivial Haar modulus (`hunimod`);
* for every `x` normalizing `M` the map `(a, v) ↦ a v⁻¹` is a homeomorphism
  `(U ∩ x U x⁻¹) × (U ∩ x Ū x⁻¹) ≃ U` (`hdec`);
* a continuous automorphism `θ` of `G` exchanges `U` and `Ū`, preserves `M`, inverts it
  (`θ m = m⁻¹`), and satisfies `x⁻¹ θ(x) ∈ M` for `x` normalizing `M`.

Then for `x` normalizing `M` and `l ∈ M`,

`δ_B(l) · δ_B(x⁻¹ l x) = δ_{U ∩ x U x⁻¹}(l)²`,

where `δ_H` is the modulus of conjugation by `M` on the Haar measure of `H`
(`HaarModulus.closedRestrictCharacter`). This is the hypothesis on the moduli in
`BorelData.jacquetStatement_of_bruhat` and `BorelData.jacquetStatement_of_matrixModel`.

## Proof

Write `I_x = U ∩ x U x⁻¹` and `V_x = U ∩ x Ū x⁻¹`.

1. By the decompositions at `x` and at `x⁻¹` and
   `HarmonicAnalysis.closedRestrictCharacter_eq_mul_of_decomposition`,
   `δ_B(l) = δ_{I_x}(l) δ_{V_x}(l)` and `δ_B(l') = δ_{I_{x⁻¹}}(l') δ_{V_{x⁻¹}}(l')` with
   `l' = x⁻¹ l x`.
2. Conjugation by `x` carries `I_{x⁻¹}` onto `I_x` and `V_{x⁻¹}` onto `Ū ∩ x U x⁻¹`, so by
   `Aubert.General.closedRestrictCharacter_conj` the moduli at `l'` equal those of
   `I_x` and `Ū ∩ x U x⁻¹` at `l`.
3. `θ` carries `V_x` onto `Ū ∩ x U x⁻¹`: it exchanges `U` and `Ū`, and `θ(x) = x m` with
   `m ∈ M` normalizing `U`. Since `θ` inverts `M`,
   `Aubert.General.GroupTransport.closedRestrictCharacter_transport` gives
   `δ_{V_x}(l) = δ_{Ū ∩ x U x⁻¹}(l)⁻¹`.
4. Multiplying, the factors of `V_x` and `Ū ∩ x U x⁻¹` cancel and `δ_{I_x}(l)²` remains.

For the unramified principal series this identity is the computation behind the graded
pieces of the Jacquet module in Casselman, *The unramified principal series of p-adic groups
I. The spherical function*, Compositio Math. 40 (1980), §2, p. 395, which refers to
Casselman's notes on admissible representations, §6.3 and Theorem 6.3.5. The proof above
follows the standard argument through Haar measures on the cells and does not use the
algebraic group structure of `G`.
