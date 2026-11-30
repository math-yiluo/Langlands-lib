# Block floors of a block-Levi element with ordered eigenvalue slopes

Module `Langlands.Representation.Jacquet.SlopeFloor`, namespace `Langlands.Jacquet`.

## Statement

`SlopeFloorStatement` (universes `u` for `F` and `v` for `E`) says the following.
Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`, with its
`ValuativeRel` and topology), let `ϖ ∈ Fˣ` be a uniformizing element for the valuation of `F`
(`Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ`: `v(ϖ) < 1` and every nonzero
element of `F` has valuation an integer power of `v(ϖ)`), and let `B` be a block shape of `n`
with block sizes `n_i = B.size i`. Then there are sets `Ω_i ⊆ GL_{n_i}(F)`, one for each block
`i`, each of them compact, with the following property.

Let `E` be a field with a valuative relation and `φ : F →+* E` a ring homomorphism with
`ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b` for all `a b : F`. Let `ℓ = (ℓ_i)_i` be
an element of the block Levi `B.Levi F = ∏_i GL_{n_i}(F)`, `h ∈ B.Levi E` and
`d : Fin n → Eˣ`, and assume

- `(B.leviEmbedding E h)⁻¹ * GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
  B.leviEmbedding E h = Iwasawa.diagonalUnits d`, so `d` lists the eigenvalues of
  `B.leviEmbedding F ℓ` in `E`, block by block;
- `ValuativeRel.valuation E (d x) = ValuativeRel.valuation E (d z)` whenever the coordinates
  `x` and `z` lie in the same block (`B.coordinateBlock x = B.coordinateBlock z`);
- `ValuativeRel.valuation E (d x) < ValuativeRel.valuation E (d z)` whenever the block of `x`
  precedes the block of `z`.

Then there are `x = (x_i)_i ∈ B.Levi F` and integers `k : Fin B.length → ℤ`, with `k j ≤ k i`
whenever `i < j`, such that for every block `i`

`GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i) ∈ Ω i`.

The sets `Ω_i` depend only on `F`, `ϖ` and `B`, not on `E`, `φ`, `ℓ`, `h` or `d`.

The theorem `slopeFloor` proves the statement.

In other words, `ℓ_i = x_i (ϖ^{k_i} ω_i) x_i⁻¹` with `ω_i ∈ Ω_i`: up to conjugation in the
Levi `M = B.Levi F`, the element `ℓ` is the product of the element `a = (ϖ^{k_i} · 1_{n_i})_i`
of the center of `M` and an element of the compact set `∏_i Ω_i`. Since the `k_i` weakly
decrease, the eigenvalues `ϖ^{k_i - k_j}` (`i < j`) of `Ad a` on the upper block unipotent
radical `N` have absolute value at most `1`. The hypotheses on the eigenvalues say that the
eigenvalues `d_x / d_z` of `Ad ℓ` on the Lie algebra of `M` (`x`, `z` in one block) have
absolute value `1` and that `Ad ℓ` strictly contracts `N`.

## Further results

- `valuation_coeff_prod_X_sub_C_le_one`: for a field `E` with a valuative relation, a finite
  set `s` and `r : ι → E` with `v(r x) ≤ 1` for `x ∈ s`, every coefficient of
  `∏_{x ∈ s} (X - C (r x))` has valuation at most `1`.
- `valuation_map_le_iff`: for `φ` as above,
  `v_E(φ a) ≤ v_E(φ b) ↔ v_F(a) ≤ v_F(b)`.
- `valuation_charpoly_coeff_le_one`: if `A ∈ GL_s(F)`, `y ∈ GL_s(E)` and `r : Fin s → Eˣ`
  satisfy `y⁻¹ * map φ A * y = diag(r)` and `v(r x) ≤ 1` for all `x`, then every coefficient
  of the characteristic polynomial of `A` has valuation at most `1`.
- `conj_scalar_mul_eq`: under the same diagonalization, for `t ∈ Fˣ`,
  `y⁻¹ * map φ (scalar t * A) * y = diag(x ↦ φ(t) r x)`.
- `map_det_eq_prod_of_conj`: under the same diagonalization, `φ (det A) = ∏_x r x`.
- `det_scalar_mul`: `det (scalar t * A) = t ^ s * det A` for `A ∈ GL_s(F)`.
- `block_floor`: let `0 < s`, let `A ∈ GL_s(F)` be diagonalized as above by eigenvalues
  `r x` of one common valuation, let `ϖ ∈ Fˣ` with `v(ϖ) < 1` and `a ∈ ℤ` with
  `v(det A) = v(ϖ)^a`. With `k = a / s` (integer division rounding towards `-∞`, as `s > 0`),
  every coefficient of the characteristic polynomial of `scalar (ϖ ^ (-k)) * A` has valuation
  at most `1`, and `v(ϖ)^s ≤ v(det (scalar (ϖ ^ (-k)) * A))`.
- `exists_blockFloor`: under the hypotheses of the statement on `φ`, `ℓ`, `h` and `d`, there
  are integers `k_i`, with `k j ≤ k i` for `i < j`, such that for every block `i` the
  characteristic polynomial of `scalar (ϖ ^ (-k i)) * ℓ i` has coefficients of valuation at
  most `1` and its determinant has valuation at least `v(ϖ)^{n_i}`.
- `conj_leviEmbedding_conj`: if `h` diagonalizes `φ(ℓ)` to `diag(d)` as in the statement and
  `x ∈ B.Levi F`, then `(map φ x)⁻¹ h` diagonalizes `φ(x⁻¹ ℓ x)` to the same `diag(d)`.
- `exists_isCompact_conj_of_charpoly`: for `s ∈ ℕ` and `r ∈ F`, `r ≠ 0`, there is a compact
  `Ω ⊆ GL_s(F)` such that every `g ∈ GL_s(F)` whose characteristic polynomial has coefficients
  of valuation at most `1` and with `v(r) ≤ v(det g)` has a conjugate `x⁻¹ g x ∈ Ω`.

## Proof

`valuation_coeff_prod_X_sub_C_le_one`. Each factor `X - C (r x)` lies in the subring of
polynomials that lift to the valuation integers (`Polynomial.liftsRing`), hence so does the
product, and `Polynomial.lifts_iff_coeff_lifts` puts each coefficient in the integers.

`valuation_map_le_iff` rewrites both comparisons through `Valuation.vle_iff_le`.

`valuation_charpoly_coeff_le_one`. The characteristic polynomial is invariant under
conjugation by units (`Matrix.charpoly_units_conj'`) and commutes with `φ`
(`Matrix.charpoly_map`), so `φ` maps the characteristic polynomial of `A` to
`∏_x (X - C (r x))`. Its coefficients are integral by the first result, and
`valuation_map_le_iff` with `b = 1` transfers the bound to `F`.

`conj_scalar_mul_eq` uses that `map φ` sends the scalar matrix of `t` to that of `φ(t)`, which
is central. `map_det_eq_prod_of_conj` takes determinants of the diagonalization.
`det_scalar_mul` is `det (t · 1) = t ^ s`.

`block_floor`. Write `a = s k + e` with `e = a mod s ∈ [0, s)`. Then
`v(det (ϖ^{-k} A)) = v(ϖ)^{-ks} v(ϖ)^a = v(ϖ)^e ≥ v(ϖ)^s`, which is the second claim. The
eigenvalues of `ϖ^{-k} A` are `φ(ϖ^{-k}) r x` (`conj_scalar_mul_eq`); they have one common
valuation `w`, and `w^s = v(φ(det (ϖ^{-k} A))) ≤ 1` by `map_det_eq_prod_of_conj`, so `w ≤ 1`
and `valuation_charpoly_coeff_le_one` gives the first claim.

`exists_blockFloor`. By `conj_block_eq_diagonalUnits` (module
`Langlands.Representation.Jacquet.SlopeDiscriminant`) the block `h_i` diagonalizes
`φ(ℓ_i)` with eigenvalues `t_i = (d (indexEquiv (i, j)))_j`, of one common valuation `w_i`.
As `ϖ` is uniformizing, `v(det ℓ_i) = v(ϖ)^{a_i}` for some `a_i ∈ ℤ`; take
`k_i = a_i / n_i` and apply `block_floor`. For `i < i'`, `v_E(φ(det ℓ_i)) = w_i^{n_i}` and
`w_i < w_{i'}` give `v(det ℓ_i)^{n_{i'}} < v(det ℓ_{i'})^{n_i}` in `F`, that is
`v(ϖ)^{a_i n_{i'}} < v(ϖ)^{a_{i'} n_i}`, so `a_{i'} n_i < a_i n_{i'}` because
`m ↦ v(ϖ)^m` is strictly decreasing. With `q = a_{i'} / n_{i'}`, `q n_{i'} ≤ a_{i'}` gives
`q n_i n_{i'} < a_i n_{i'}`, hence `q n_i ≤ a_i` and `q ≤ a_i / n_i`.

`conj_leviEmbedding_conj` rewrites with `map_leviEmbedding` (module
`Langlands.Representation.Jacquet.CoprimeBlockConjugation`) and simplifies the group word.

`exists_isCompact_conj_of_charpoly`. Give `F` its complete ultrametric normed field structure
`LocalGalois.localNormedField F`. `ConjugationDomain.exists_isCompact_conj_of_integral`
(module `Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof`), applied to the
matrix algebra `M_s(F)`, gives a compact `K ⊆ M_s(F)` containing a conjugate of every root
of every monic polynomial over `F` with coefficients of norm at most `1`. The set
`S = K ∩ {M | ‖r‖ ≤ ‖det M‖}` is compact and consists of invertible matrices, inversion is
continuous on `S`, so `T = {M⁻¹ | M ∈ S}` is compact, and `Ω`, the preimage of `S × T` under
the closed embedding `Units.embedProduct`, is compact. For `g` as in the statement, the
Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`) makes `g` a root of its characteristic
polynomial, so a conjugate of `g` lies in `K`; it lies in `S` because conjugation preserves
the determinant, and its inverse lies in `T`.

`slopeFloor` takes `Ω_i` from `exists_isCompact_conj_of_charpoly` with `s = n_i` and
`r = ϖ^{n_i}`, the integers `k_i` from `exists_blockFloor`, and the conjugators `x_i` from
`Ω_i`; the scalar `ϖ^{-k_i}` commutes with the conjugation.

## Source and provenance

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in W. H. Barker and P. J. Sally (eds.), *Harmonic Analysis on Reductive Groups*,
Progr. Math. 101, Birkhäuser (1991), §3, proof of Proposition 4, printed p. 108 (PDF p. 119).
For a Cartan subgroup `T ⊆ M`, Clozel writes `T ∩ M_c^+` as "a finite union of sets of the
form `A^+ T_c t_i`, where `T_c` is the maximal compact subgroup of `T`, and `t_i ∈ T`", writes
`γ = a c t_i` accordingly, and uses that "`c t_i` remains in a compact subset". Here `M_c^+`
(printed p. 107) is the set of `m ∈ M` whose adjoint eigenvalues on the Lie algebra of `M`
have absolute value `1` and whose adjoint action strictly contracts `N`.

The statement of this module is a derived `GL_n` analogue for the standard block parabolics,
proved for this formalization. It is not restricted to one Cartan subgroup: the central
element `a = (ϖ^{k_i})_i` of `M` is chosen block by block from the valuation of the
determinant, and the compact sets come from conjugating elements with integral characteristic
polynomial into a fixed compact set, after conjugation inside `M`. The chamber condition
proved for `a` is the closed one, `k_j ≤ k_i` for `i < j`.
