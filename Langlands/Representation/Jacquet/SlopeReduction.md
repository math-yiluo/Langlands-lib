# Slope reduction of regular semisimple elements of `GL_n`

Module `Langlands.Representation.Jacquet.SlopeReduction`, namespace `Langlands.Jacquet`.

## Statement

`SlopeReductionStatement` (universe `u` for `F`) says the following. Let `F` be a
nonarchimedean local field (`IsNonarchimedeanLocalField F`, with its `ValuativeRel` and
topology), let `ϖ ∈ Fˣ` be a uniformizing element for the valuation of `F`
(`Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ`) and let `m ∈ ℕ`. Then there are
sets `Ω B i ⊆ GL_{n_i}(F)`, one for each block shape `B` of `m + 1` and each block `i` of `B`
(of size `n_i = B.size i`), each of them compact, with the following property.

For every regular semisimple `g ∈ GL_{m+1}(F)` (`IsRegularSemisimple g`: the characteristic
polynomial of `g` is separable) there are a block shape `B` of `m + 1`, an element
`P ∈ GL_{m+1}(F)`, elements `ℓ = (ℓ_i)_i` and `x = (x_i)_i` of the block Levi
`B.Levi F = ∏_i GL_{n_i}(F)` and integers `k : Fin B.length → ℤ` such that

1. `P⁻¹ * g * P = B.leviEmbedding F ℓ`;
2. every neighbourhood `U` of `1` in `GL_{m+1}(F)` contains a compact open subgroup `L` with
   `IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
   (B.oppositeUnipotentSubgroup F) (B.leviEmbedding F ℓ)`: the Iwahori factorization of `L`
   with respect to the upper block parabolic and its opposite, and the contraction conditions
   at `B.leviEmbedding F ℓ` used in Casselman's comparison of characters with Jacquet modules;
3. writing `|·|` for `LocalField.residueNormalizedAbsoluteValue F`,
   `|weylDiscriminant (B.leviEmbedding F ℓ)| =
     (∏_i |weylDiscriminant (ℓ i)|) · ∏_i ∏_{j > i} |det ℓ_j|^{n_i} / |det ℓ_i|^{n_j}`;
4. `k j ≤ k i` whenever `i < j`;
5. for every block `i`, the element
   `ω_i = GeneralLinear.scalar (ϖ ^ (-k i)) * ((x i)⁻¹ * ℓ i * x i)` lies in `Ω B i`, is
   regular semisimple, and `weylDiscriminant ω_i = weylDiscriminant (ℓ i)`.

The sets `Ω B i` depend only on `F`, `ϖ`, `m`, `B` and `i`, not on `g`. The theorem
`slopeReduction` proves the statement; `exists_slope_reduction` is the same result with
`ϖ`, its uniformizing property and `m` as explicit arguments.

In words: up to conjugation, `g` lies in the Levi `M = ∏_i GL_{n_i}(F)` of the upper block
parabolic `P_B = M N` whose blocks collect the eigenvalues of `g` of equal absolute value,
ordered so that the absolute values increase from the first block to the last. Then `g`
contracts `N`, Casselman's adapted compact open subgroups exist at `ℓ`, the discriminant
factorizes as `|D_G(ℓ)| = |D_M(ℓ)| δ_{P_B}(ℓ)^{-1}`, and, after a further conjugation inside
`M`, `ℓ` is the product of the central element `a = (ϖ^{k_i} · 1_{n_i})_i` of `M` and an
element `ω = (ω_i)_i` of the fixed compact set `∏_i Ω B i`. The condition on the `k_i` says
that the eigenvalues `ϖ^{k_i - k_j}` (`i < j`) of `Ad a` on `N` have absolute value at most `1`.

## Further results

- `isRegularSemisimple_iff_injective_of_conj`: for a ring homomorphism `φ : F →+* E` of
  fields, `A ∈ GL_s(F)`, `y ∈ GL_s(E)` and `r : Fin s → Eˣ` with
  `y⁻¹ * GeneralLinearGroup.map φ A * y = Iwasawa.diagonalUnits r`, the element `A` is
  regular semisimple exactly when the entries `r x` are pairwise distinct.
- `Langlands.BaseChange.isRegularSemisimple_conj_iff`: `P⁻¹ A P` is regular semisimple exactly when `A` is.

## Proof

`isRegularSemisimple_iff_injective_of_conj`. The characteristic polynomial is invariant under
conjugation by units (`Matrix.charpoly_units_conj'`) and commutes with `φ`
(`Matrix.charpoly_map`), so `φ` maps the characteristic polynomial of `A` to
`∏_x (X - C (r x))` (`Matrix.charpoly_diagonal`). Separability is preserved and reflected by a
field homomorphism (`Polynomial.separable_map`), and `∏_x (X - C (r x))` is separable exactly
when the `r x` are distinct (`Polynomial.separable_prod_X_sub_C_iff`).
The conjugation criterion follows from invariance of the characteristic polynomial under conjugation.

`exists_slope_reduction`. For each block shape `B` of `m + 1`, `slopeFloor` (module
`Langlands.Representation.Jacquet.SlopeFloor`) gives the compact sets `Ω B i`. Given `g`,
`exists_slope_conjugation` (module `Langlands.Representation.Jacquet.SlopeConjugation`) gives
a nonarchimedean local field `E` with a closed embedding `φ : F →+* E` compatible with the
valuative relations, a block shape `B`, `P ∈ GL_{m+1}(F)` with `P⁻¹ g P` in the block Levi,
say `P⁻¹ g P = B.leviEmbedding F ℓ`, and `h = B.leviEmbedding E h'` in the block Levi over `E`
with `h⁻¹ φ(P⁻¹ g P) h = diag(d)`, where the valuations of the `d x` are constant on blocks and
strictly increase from block to block. Then:

- item 2 is `exists_iwahoriContraction_of_conj_diagonal` (module
  `Langlands.Representation.Jacquet.SplitIwahoriContraction`) applied to `P⁻¹ g P`;
- item 3 is `slopeDiscriminant` (module `Langlands.Representation.Jacquet.SlopeDiscriminant`);
- `x`, `k`, item 4 and the membership `ω_i ∈ Ω B i` come from the block floors of `slopeFloor`
  applied to `ℓ`, `h'` and `d`.

For the regularity of `ω_i`: `B.leviEmbedding F ℓ` is regular semisimple by
`Langlands.BaseChange.isRegularSemisimple_conj_iff`, so the entries `d x` are pairwise distinct by
`isRegularSemisimple_iff_injective_of_conj`. By `conj_leviEmbedding_conj` (module
`SlopeFloor`), `x⁻¹ ℓ x` is diagonalized to the same `diag(d)`, by `conj_block_eq_diagonalUnits`
(module `SlopeDiscriminant`) its block `i` is diagonalized to the entries `d` on block `i`, and
by `conj_scalar_mul_eq` (module `SlopeFloor`) the element `ω_i` is diagonalized to
`φ(ϖ^{-k_i}) d` on block `i`. These entries are pairwise distinct (cancel the nonzero factor
`φ(ϖ^{-k_i})` and use the injectivity of `B.indexEquiv`), so `ω_i` is regular semisimple by
`isRegularSemisimple_iff_injective_of_conj` again.

For the discriminant of `ω_i`: `weylDiscriminant_center_mul` (module
`Langlands.BaseChange.CharacterDiscriminantCentralTranslation`) shows that multiplication by
the central element `GeneralLinear.scalarToCenter (ϖ ^ (-k i))` does not change the Weyl
discriminant, and `weylDiscriminant_conj` (module
`Langlands.BaseChange.WeylDiscriminantEigenvalues`) shows that conjugation by `x i` does not
change it.

`slopeReduction` introduces the data and applies `exists_slope_reduction`.

## Source and provenance

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in W. H. Barker and P. J. Sally (eds.), *Harmonic Analysis on Reductive Groups*,
Progr. Math. 101, Birkhäuser (1991), §3, proof of Proposition 4, printed pp. 107–108. Clozel
uses the Casselman–Deligne stratification: `G` is the finite union of the sets
`G(M_c^+) = {x m x⁻¹ : x ∈ G, m ∈ M_c^+}` over standard parabolic subgroups `P = MN`, where
`M_c^+` (printed p. 107) is the set of `m` in the compact part `M_c` of `M` (the adjoint
eigenvalues of `m` have absolute value `1`) whose adjoint action strictly contracts `N`. He
uses `|D_{G/M}(γ)| = δ_P^{-1}(γ)` for `γ ∈ M_c^+` and, on printed p. 108, writes the elements
of `T ∩ M_c^+`, for a Cartan subgroup `T ⊆ M`, as `γ = a c t_i` with `a ∈ A^+` and `c t_i` in a
compact subset.

The statement of this module is a derived `GL_n` analogue of these three steps for the
standard block parabolics, proved for this formalization by combining the results of the
modules named in the proof. It differs from Clozel's formulation in two respects. The block
Levi element `ℓ` is required to contract `N` and to have eigenvalues of equal absolute value
within each block, which is the `GL_n` form of `M_c^+`. The compact sets are not attached to a
Cartan subgroup: the central element `(ϖ^{k_i})_i` is chosen block by block from the valuation
of the determinant, and the compact set `Ω B i` comes from conjugating elements with integral
characteristic polynomial into a fixed compact set. The chamber condition proved for the
central element is the closed one, `k_j ≤ k_i` for `i < j`.
