# Reduction of the discrete-series discriminant bound to compact sets

Module `Langlands.BaseChange.SquareIntegrableCharacterBoundReduction`, namespace
`Langlands.BaseChange`.

## Statement

`SquareIntegrableCharacterBoundReductionStatement` (universe `u` for the field, `uV` for the
representation spaces) says the following. Let `F` be a nonarchimedean local field of
characteristic zero (`Field F`, `ValuativeRel F`, `TopologicalSpace F`,
`IsNonarchimedeanLocalField F`, `CharZero F`). Give every `GL_n(F) = GeneralLinear n F` the
Hausdorff, locally compact and totally disconnected structure of
`LocalFieldTopology.generalLinear_t2Space`, `generalLinear_locallyCompactSpace` and
`generalLinear_totallyDisconnectedSpace`. Write `|·|` for the normalized absolute value
`LocalField.residueNormalizedAbsoluteValue F` and `D(g) = weylDiscriminant g` for the Weyl
discriminant (the coefficient of `X^n` in the characteristic polynomial of `Ad g - 1`).

Assume the **compact bound** for `F`: for every `s ∈ ℕ`, every complex vector space `W` in
universe `uV`, every admissible representation `τ` of `GL_s(F)` on `W` that is irreducible
(`τ.IsIrreducible`) and every compact set `K ⊆ GL_s(F)`, there is a real `C` such that
`‖c‖ · √|D(g)| ≤ C` for all regular semisimple `g ∈ K` (`IsRegularSemisimple g`: the
characteristic polynomial of `g` is separable) and all local character values `c` of `τ` at `g`
(`HasCharacterValue τ hτ g c`).

Then for every `n ∈ ℕ`, every complex vector space `V` in universe `uV` and every
representation `ρ` of `GL_n(F)` on `V` that is square-integrable modulo the center
(`IsSquareIntegrable ρ`) and irreducible, there is a real `C` with

`‖c‖ · √|D(g)| ≤ C`

for every regular semisimple `g ∈ GL_n(F)` and every local character value `c` of `ρ` at `g`
(`HasCharacterValue ρ hρ.isAdmissible g c`).

The hypothesis is the local boundedness of `|D|^{1/2} Θ_τ` on compact sets, Harish-Chandra's
*Admissible invariant distributions on reductive p-adic groups* (1999), Theorem 16.3,
specialized to `GL_s(F)` and stated with `F` fixed. The conclusion is the bound of Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic group* (in *Harmonic
Analysis on Reductive Groups*, Progress in Mathematics 101, 1991), §3, Proposition 4, for
square-integrable `ρ`, in the form noted at the end of its proof ("in fact, we can take
`r = 0`"): `|D_G|^{1/2} |Θ_ρ|` is bounded on the regular set.

The theorem `squareIntegrableCharacterBoundReduction` proves the statement.

## Further results

All in a section with `F` as above.

- `leviModulus_topologicalData_coe`: for a block shape `B` of `n` and `ℓ` in the block Levi
  `B.Levi F = ∏_i GL_{n_i}(F)`, the real value of the modulus character
  `(CharZeroLocalField.topologicalData F).leviModulus B ℓ` of the standard upper block
  parabolic is `∏_i ∏_{j > i} |det ℓ_i|^{n_j} / |det ℓ_j|^{n_i}`.
- `residueNormalizedAbsoluteValue_le_one_of_isUniformizingElement`: a uniformizing element `ϖ`
  has `|ϖ| ≤ 1` (this lemma does not use `CharZero F`).
- `weylDiscriminant_conj_inv`: `D(P⁻¹ g P) = D(g)` in `GL_n` over any field.
- `exists_blockShape_bound`: the bound along one block shape. Assume the compact bound for `F`
  as in the statement. Let `ρ` be an irreducible representation of `GL_{m+1}(F)` that is
  square-integrable modulo the center, `ϖ` a uniformizing element, `B` a block shape of `m + 1`
  and `Ω i ⊆ GL_{n_i}(F)` compact sets. Then there is a real `C` with the following property.
  Let `ℓ, x ∈ B.Levi F` and `k : Fin B.length → ℤ` be such that every neighbourhood of `1`
  contains a compact open subgroup `L` with
  `IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
  (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F ℓ)`, `k j ≤ k i` for `i < j`, and every
  `ω_i = ϖ^{-k_i} x_i⁻¹ ℓ_i x_i` lies in `Ω i`, is regular semisimple and has
  `D(ω_i) = D(ℓ_i)`. Then every local character value `c` of `ρ` at `B.leviEmbedding F ℓ`
  satisfies `‖c‖ · ∏_i √|D(ℓ_i)| ≤ √δ(ℓ) · C`, where `δ` is the modulus character above.
- `squareIntegrableCharacterDiscriminantBound_of_compact`: the conclusion of the statement for
  a fixed field `F`, given the compact bound for `F`.

## Proof

`leviModulus_topologicalData_coe` unfolds `leviModulus_apply` (module
`Langlands.Group.GL.BlockModulus`) and identifies `determinantNorm` with `|det ·|` by
`residueNormalizedAbsoluteValue_eq_normalizedAbs` (module
`Langlands.LocalField.PadicResidueNormalization`).
`residueNormalizedAbsoluteValue_le_one_of_isUniformizingElement` is
`LocalField.residueNormalizedAbsoluteValue_le_of_vle` applied to `ϖ ≤ᵥ 1`.
`weylDiscriminant_conj_inv` is `weylDiscriminant_conj` (module
`Langlands.BaseChange.WeylDiscriminantEigenvalues`) for `P⁻¹`.

`exists_blockShape_bound` follows Clozel's proof (printed pp. 107–108) for the standard block
parabolic `P = MN` of `B`, with `T` the topological data
`CharZeroLocalField.topologicalData F`.

1. *Composition factors.* `ρ` has finite length (`SmoothRep.hasFiniteLength_of_isIrreducible`),
   so its normalized Jacquet module `J = (T.normalizedJacquetFunctor B).obj ρ` is admissible
   (`Parabolic.isAdmissible_normalizedJacquet`) and of finite length
   (`Parabolic.coarseJacquet_hasFiniteLength`). By `Character.compositionFactorCharacter` there
   are irreducible admissible subquotients `σ_1, …, σ_r` of `J` such that, whenever every
   `σ_j` has a character value `c_j` at a point, `J` has the value `∑_j c_j` there.
2. *Exponents.* By `squareIntegrableJacquetScalarBound`, the block scalars
   `a = (a_i · 1_{n_i})_i` act on `σ_j` by a character `χ_j(a)` with `‖χ_j(a)‖ ≤ 1` whenever
   `|a_1| ≤ |a_2| ≤ ⋯`. This is the bound `|ω(a)| ≤ 1` from the theory of exponents in
   Clozel's proof.
3. *Levi factorization.* By `Character.leviRegularCharacterFactorization`, each `σ_j` is built
   from irreducible admissible representations `τ_{j,i}` of the blocks `GL_{n_i}(F)`, and at a
   point of `B.Levi F` whose components are regular semisimple, `σ_j` has the character value
   `∏_i d_i` for some character values `d_i` of the `τ_{j,i}`. The compact bound gives
   constants `C_{j,i}` for `τ_{j,i}` on `Ω i`. The constant of the lemma is
   `C = ∑_j ∏_i max(C_{j,i}, 0)`; it does not depend on `ℓ`.
4. *Values at `ℓ`.* Given `ℓ, x, k, c`, put `a_i = ϖ^{k_i}` and `ω = (ω_i)_i`. The values
   `d_{j,i}` of `τ_{j,i}` at `ω_i` give the value `∏_i d_{j,i}` of `σ_j` at `ω`; since
   `a · ω = x⁻¹ ℓ x` and `a` acts by the scalar `χ_j(a)`, `σ_j` has the value
   `χ_j(a) ∏_i d_{j,i}` at `x⁻¹ ℓ x` (`hasCharacterValue_mul_left_of_scalar`), hence at `ℓ`
   (`HasCharacterValue.conjugate`). By step 1, `J` has the value
   `s = ∑_j χ_j(a) ∏_i d_{j,i}` at `ℓ`. By `BlockShape.normalizedJacquetCharacter` the
   unnormalized action of the block diagonal subgroup on the `N`-coinvariants is admissible and
   has the value `√δ(ℓ) · s` at the block diagonal matrix of `ℓ`. Casselman's comparison
   `Jacquet.characterValue_eq_of_iwahoriContractions`, applied with the Iwahori-contracting
   subgroups at `B.leviEmbedding F ℓ`, gives `c = √δ(ℓ) · s`.
5. *Estimate.* Since `|ϖ| ≤ 1` and `k` decreases, `i ↦ |a_i| = |ϖ|^{k_i}` is monotone, so
   `‖χ_j(a)‖ ≤ 1`. Using `D(ω_i) = D(ℓ_i)` and the constants of step 3,
   `‖s‖ · ∏_i √|D(ℓ_i)| ≤ ∑_j ∏_i ‖d_{j,i}‖ √|D(ω_i)| ≤ C`, and multiplying by `√δ(ℓ)` gives
   the claim.

`squareIntegrableCharacterDiscriminantBound_of_compact`. For `n = 0` the bound is
`squareIntegrableCharacterDiscriminantBound_of_rank_le_one` (module
`Langlands.BaseChange.CharacterDiscriminantCentralTranslation`). For `n = m + 1`, choose a
uniformizing element `ϖ` (`Iwasawa.exists_isUniformizingElement`) and take the compact sets
`Ω B i` of `Jacquet.exists_slope_reduction` (module
`Langlands.Representation.Jacquet.SlopeReduction`). The lemma `exists_blockShape_bound` gives a
constant `C_B` for each of the finitely many block shapes `B` of `m + 1` (instance
`finiteBlockShape`); let `C_0` bound all of them (`Finite.exists_le`). Given a regular
semisimple `g` and a character value `c` at `g`, the slope reduction gives `B`, `P`, `ℓ`, `x`,
`k` with `P⁻¹ g P = B.leviEmbedding F ℓ`, the Iwahori-contracting subgroups, the factorization
`|D(B.leviEmbedding F ℓ)| = (∏_i |D(ℓ_i)|) · H` with
`H = ∏_i ∏_{j > i} |det ℓ_j|^{n_i} / |det ℓ_i|^{n_j}`, and the conditions on `k` and the
`ω_i`. Conjugation invariance moves `c` to a value at `B.leviEmbedding F ℓ`
(`HasCharacterValue.conjugate`) and gives `D(g) = D(B.leviEmbedding F ℓ)`
(`weylDiscriminant_conj_inv`). By `leviModulus_topologicalData_coe`, `δ(ℓ) · H = 1`, the
determinants being nonzero. Hence

`‖c‖ √|D(g)| = ‖c‖ (∏_i √|D(ℓ_i)|) √H ≤ √δ(ℓ) C_B √H = C_B ≤ C_0`.

This is Clozel's identity `|D_{G/M}(γ)| = δ_P^{-1}(γ)` on the contracting part of `M`, used in
the same way as in his proof. `squareIntegrableCharacterBoundReduction` applies
`squareIntegrableCharacterDiscriminantBound_of_compact` to each field.

## Relation to the sources

Clozel's proof uses the Casselman–Deligne stratification `G = ∪_P G(M_c^+)`, Casselman's
theorem `Θ_π(γ) = Θ_{π_N}(γ)` on `M_c^+`, the identity `|D_{G/M}| = δ_P^{-1}` there, the
Jordan–Hölder factors of the normalized Jacquet module, the decomposition `γ = a c t_i` with
`c t_i` in a compact set, the theory of germs for the compact part and the exponent bound
`|ω(a)| ≤ 1`. The Lean proof follows these steps for `GL_n` with the standard block
parabolics: the stratification and the decomposition come from
`Jacquet.exists_slope_reduction`, the germ bound for the compact part is the hypothesis (for
each block `GL_{n_i}`, after the factorization of the Levi representations into blocks), and
the exponent bound is `squareIntegrableJacquetScalarBound`.

Sources: Clozel 1991, §3, Proposition 4 and its proof, printed pp. 107–108; Harish-Chandra
1999, Theorem 16.3 (for the form of the hypothesis).
