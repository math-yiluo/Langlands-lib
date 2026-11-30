# The Weyl discriminant of a block-Levi element with ordered eigenvalue slopes

Module `Langlands.Representation.Jacquet.SlopeDiscriminant`, namespace `Langlands.Jacquet`.

## Statement

`SlopeDiscriminantStatement` (universes `u` for `F` and `v` for `E`) says the following.
Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`, with its
`ValuativeRel` and topology), `E` a field with a valuative relation, and `φ : F →+* E` a ring
homomorphism with `ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b` for all `a b : F`.
Let `B` be a block shape of `n` with block sizes `n_i = B.size i`, let `ℓ = (ℓ_i)_i` be an
element of the block Levi `B.Levi F = ∏_i GL_{n_i}(F)`, `h ∈ B.Levi E` and `d : Fin n → Eˣ`.
Assume

- `(B.leviEmbedding E h)⁻¹ * GeneralLinearGroup.map φ (B.leviEmbedding F ℓ) *
  B.leviEmbedding E h = Iwasawa.diagonalUnits d`, so `d` lists the eigenvalues of
  `B.leviEmbedding F ℓ` in `E`, block by block;
- `ValuativeRel.valuation E (d x) < ValuativeRel.valuation E (d z)` whenever the block of the
  coordinate `x` precedes the block of `z` (`B.coordinateBlock x < B.coordinateBlock z`).

Then, writing `|·|` for `LocalField.residueNormalizedAbsoluteValue F`, the normalized absolute
value of `F`,

`|weylDiscriminant (B.leviEmbedding F ℓ)| =
  (∏_i |weylDiscriminant (ℓ i)|) · ∏_i ∏_{j > i} |det ℓ_j|^{n_i} / |det ℓ_i|^{n_j}`.

The theorem `slopeDiscriminant` proves the statement.

In the notation of the source below: for `γ = B.leviEmbedding F ℓ` in the Levi `M` of the
upper block parabolic `P = MN`, `D_M(γ) = ∏_i D(ℓ_i)` and the second factor is
`δ_P(γ)^{-1}`, where `δ_P(γ) = ∏_{i < j} |det ℓ_i|^{n_j} / |det ℓ_j|^{n_i}` is the modulus of
`P` (the product of the same form as `leviModulus` of `Langlands.Group.GL.BlockModulus`). So the
statement is `|D_G(γ)| = |D_M(γ)| δ_P(γ)^{-1}`. The hypothesis on the valuations says that the
eigenvalues of `γ` in earlier blocks are strictly smaller in absolute value than those in
later blocks; then `Ad γ` contracts the upper block unipotent radical `N`.

## Further results

- `prod_offDiag_eq_prod_prod`: over a finite type `α`, a product over the off-diagonal pairs
  equals the double product `∏_x ∏_z` with factor `1` when `x = z`.
- `prod_prod_div`: in a commutative division monoid, for `a : Fin k → M` and
  `b : Fin l → M`, `∏_j ∏_{j'} a j / b j' = (∏_j a j)^l / (∏_{j'} b j')^k`.
- `valuation_one_sub_div_of_lt`, `valuation_one_sub_div_of_gt`: for `b ≠ 0` in a field with a
  valuative relation and its valuation `v`, `v (1 - a / b) = 1` if `v a < v b`, and
  `v (1 - a / b) = v (a / b)` if `v b < v a`.
- `conj_block_eq_diagonalUnits`: under the conjugation hypothesis of the statement, for each
  block `i`, `(h i)⁻¹ * map φ (ℓ i) * h i = diag(d (B.indexEquiv ⟨i, j⟩))_j`.
- `map_det_block_eq_prod`: under the same hypothesis,
  `φ (det ℓ_i) = ∏_j d (B.indexEquiv ⟨i, j⟩)`.
- `valuation_weylDiscriminant_leviEmbedding`: the statement with `|·|` replaced by
  `ValuativeRel.valuation F` and the right side written as the valuation of the single element
  `(∏_i weylDiscriminant (ℓ i)) * ∏_i ∏_{j > i} (det ℓ_j)^{n_i} / (det ℓ_i)^{n_j}`. This version
  needs only a field `F` with a valuative relation.
- `residueNormalizedAbsoluteValue_le_of_valuation_le`,
  `residueNormalizedAbsoluteValue_eq_of_valuation_eq`: the normalized absolute value of a
  nonarchimedean local field is monotone in the valuation, so elements of equal valuation
  have equal normalized absolute value.

## Proof

`conj_block_eq_diagonalUnits`. The coefficient map commutes with the block embedding
(`map_leviEmbedding` of `Langlands.Representation.Jacquet.CoprimeBlockConjugation`), and a
block-diagonal matrix of diagonal blocks is diagonal (`leviEmbedding_diagonalUnits` of the
same module). So the conjugation hypothesis says that the block embeddings of
`h⁻¹ * (map φ ℓ_i)_i * h` and of `(diag(d (B.indexEquiv ⟨i, j⟩))_j)_i` agree. The block
embedding is injective (`BlockShape.leviEmbedding_injective`), and the group law of
`B.Levi E` is computed blockwise.

`map_det_block_eq_prod`. Apply the determinant homomorphism to the identity of
`conj_block_eq_diagonalUnits`; the conjugating factors cancel, the determinant of a
diagonal matrix is the product of its entries, and `φ (det ℓ_i) = det (map φ ℓ_i)`
(`RingHom.map_det`).

`valuation_weylDiscriminant_leviEmbedding`. Let `v` be the valuation of `E` and
`t i j = d (B.indexEquiv ⟨i, j⟩)`. By `map_weylDiscriminant_eq_prod_of_conj` of
`Langlands.BaseChange.WeylDiscriminantEigenvalues`,
`φ (weylDiscriminant γ) = ∏_{x ≠ z} (1 - d x / d z)` and, for each block,
`φ (weylDiscriminant (ℓ i)) = ∏_{j ≠ j'} (1 - t i j / t i j')`. Rewrite the first product as
a product over pairs of block coordinates `⟨i, j⟩, ⟨i', j'⟩` through `B.indexEquiv`
(`Equiv.prod_comp`, `Fintype.prod_sigma`), grouped by the pair of blocks `(i, i')`. Then
apply `v`:

- for `i = i'` the group is `v (φ (weylDiscriminant (ℓ i)))`;
- for `i < i'` every factor `1 - t i j / t i' j'` has valuation `1`, because
  `v (t i j) < v (t i' j')` (`valuation_one_sub_div_of_lt`);
- for `i' < i` every factor has the valuation of `t i j / t i' j'`
  (`valuation_one_sub_div_of_gt`). By `prod_prod_div` and `map_det_block_eq_prod`, the
  product of these quotients is `φ ((det ℓ_i)^{n_{i'}} / (det ℓ_{i'})^{n_i})`.

Separating the diagonal and the lower triangular contributions
(`Finset.prod_mul_distrib`, `Finset.prod_ite_eq`) and exchanging the order of the two block
indices in the second (`Finset.prod_comm`, `Finset.prod_filter`) shows that
`v (φ (weylDiscriminant γ)) = v (φ X)` for the element `X` of `F` on the right side. Finally
`v (φ a) ≤ v (φ b) ↔ v_F a ≤ v_F b` by the compatibility hypothesis on `φ` and
`Valuation.vle_iff_le`, so the valuations of the two elements of `F` agree.

`residueNormalizedAbsoluteValue_le_of_valuation_le`. By definition the normalized absolute
value is the image of the valuation under the order isomorphism
`IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F` followed by the strictly monotone
map `WithZeroMulInt.toNNReal` with base the residue cardinality, which is greater than `1`.

`slopeDiscriminant` applies `residueNormalizedAbsoluteValue_eq_of_valuation_eq` to
`valuation_weylDiscriminant_leviEmbedding` and expands the absolute value of the product
using multiplicativity.

## Source and provenance

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in W. H. Barker and P. J. Sally (eds.), *Harmonic Analysis on Reductive Groups*,
Progr. Math. 101, Birkhäuser (1991), §3, proof of Proposition 4, printed p. 107 (PDF p. 118).
For a standard parabolic subgroup `P = MN`, Clozel lets `M_c` be the set of elements `m ∈ M`
such that the eigenvalues of `Ad m` (on the Lie algebra of `M`) have absolute value `1`, and
`M_c^+ = {m ∈ M_c : Ad m strictly contracting on N}`. Writing
`D_G(γ) = D_{G/M}(γ) D_M(γ)`, he states that "the usual computation (cf. [4c]) shows
`|D_{G/M}(γ)| = δ_P^{-1}(γ)` if `γ ∈ M_c^+`".

The statement of this module is a derived `GL_n` version of that computation for the standard
block parabolics. Its hypotheses are the displayed block diagonalization and the strict
valuation inequalities between eigenvalues in different blocks. It does not assume the
condition defining `M_c`: eigenvalues in the same block may have different absolute values.
The eigenvalue ratios within a block only enter `D_M(γ)`. For eigenvalues `d_x` in an earlier
block and `d_z` in a later one, `|d_x / d_z| < 1`, so `|1 - d_x / d_z| = 1` and
`|1 - d_z / d_x| = |d_z / d_x|`; the product of these factors over all such pairs is
`δ_P(γ)^{-1}`. The proof through the eigenvalue formula of
`Langlands.BaseChange.WeylDiscriminantEigenvalues` is derived for this formalization.
