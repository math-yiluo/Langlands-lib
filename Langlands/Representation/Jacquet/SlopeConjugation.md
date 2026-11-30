# Slope conjugation of regular semisimple elements of `GL_n` over a local field

Module `Langlands.Representation.Jacquet.SlopeConjugation`, namespace `Langlands.Jacquet`.

## Statement

`SlopeConjugationStatement` (universe `u`) says: let `F` be a nonarchimedean local field
(`IsNonarchimedeanLocalField F`, with its `ValuativeRel` and topology) and
`g ∈ GL_n(F)` regular semisimple (`IsRegularSemisimple g`, that is, the characteristic
polynomial of `g` is separable). Then there are

- a nonarchimedean local field `E` in the same universe, given by a field structure, a
  valuative relation, a topology and an `IsNonarchimedeanLocalField` instance;
- a ring homomorphism `φ : F →+* E` that is a closed embedding and satisfies
  `ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b` for all `a b : F`;
- a block shape `B` of `n`, `P ∈ GL_n(F)`, `h ∈ GL_n(E)` and `d : Fin n → Eˣ`,

such that

- `P⁻¹ * g * P` lies in the block Levi `B.leviSubgroup F`;
- `h` lies in the block Levi `B.leviSubgroup E`;
- `h⁻¹ * GeneralLinearGroup.map φ (P⁻¹ * g * P) * h = Iwasawa.diagonalUnits d`;
- `ValuativeRel.valuation E (d x) = ValuativeRel.valuation E (d z)` whenever the
  coordinates `x` and `z` lie in the same block (`B.coordinateBlock x = B.coordinateBlock z`);
- `ValuativeRel.valuation E (d x) < ValuativeRel.valuation E (d z)` whenever the block of
  `x` precedes the block of `z`.

The theorem `slopeConjugation` proves the statement, and `exists_slope_conjugation` is the
same result for a fixed `F`, `n` and `g`.

In words: a conjugate of `g` over `F` is block diagonal, each block collects the eigenvalues
of `g` of one absolute value, the absolute values increase strictly from the first block to
the last, and each block is diagonalized over an extension field by a block-diagonal change of
basis. Here the eigenvalues are the entries `d x`, which are the roots of the characteristic
polynomial of `g` in `E`.

## Further results

- `exists_coprime_grouping`: for a field `K`, a monic separable `χ : K[X]` and any function
  `val : K[X] → α` into a linear order, there are a finset `S` of `α` and pairwise coprime
  monic polynomials `Q c` (`c ∈ S`) dividing `χ`, with `∏_{c ∈ S} Q c = χ`, such that every
  monic irreducible factor `P` of `Q c` has `val P = c`. The polynomial `Q c` is the product
  of the monic irreducible factors `P` of `χ` with `val P = c`.
- `exists_iwahoriContraction_of_isRegularSemisimple`: for regular semisimple
  `g ∈ GL_{m+1}(F)` there are a block shape `B` of `m + 1` and `P ∈ GL_{m+1}(F)` with
  `P⁻¹ * g * P ∈ B.leviSubgroup F` such that every neighborhood `U` of `1` in
  `GL_{m+1}(F)` contains a compact open subgroup `L` with
  `IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
  (B.oppositeUnipotentSubgroup F) (P⁻¹ * g * P)`.

## Proof

`exists_coprime_grouping`. The normalized factors of `χ` (Mathlib's `normalizedFactors`) are
monic and irreducible; they are distinct because `χ` is squarefree
(`squarefree_iff_nodup_normalizedFactors`), so the product of the finset of normalized factors
is associated to `χ`, hence equal to `χ` since both are monic. Let `S` be the image of this
finset under `val` and `Q c` the product of the factors in the fiber over `c`. The product
over `S` of the `Q c` is `χ` by `Finset.prod_fiberwise_of_maps_to`. For `c ≠ c'` the
fibers are disjoint, so `Q c * Q c'` divides `χ`, and a separable polynomial that is a
product `Q c * Q c'` has coprime factors (`Polynomial.Separable.of_dvd` and
`Polynomial.Separable.isCoprime`). A monic irreducible `P` dividing `Q c` is prime, so it
divides one factor in the fiber over `c`; as both are monic and irreducible they are equal, and
`val P = c`.

`exists_slope_conjugation`. Give `F` the normed field structure
`LocalGalois.localNormedField F` defined by its valuation. Let `χ` be the characteristic
polynomial of `g`, which is monic and separable, and apply `exists_coprime_grouping` with
`val = spectralValue`, Mathlib's spectral value of a polynomial over a normed field. Let `E`
be the splitting field `SplittingField χ`, with the local field structure of
`Langlands.LocalField.FiniteExtension`: the norm is the spectral norm `spectralNorm F E`
(`FiniteExtension.normedField`), the valuative relation is that of the spectral valuation
(`FiniteExtension.valuativeRel`), and `FiniteExtension.isLocalField` makes `E` a
nonarchimedean local field. Let `φ` be `algebraMap F E`. It is an isometry for these norms
(Mathlib's `algebraMap_isometry`), hence a closed embedding because `F` is complete
(`LocalGalois.localNormedField_complete`), and it preserves the valuative relation by
`FiniteExtension.algebraMap_vle_iff`.

By the Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`) the product of the `Q c`
annihilates `g`. Each `Q c` divides `χ`, so its image in `E` splits and has distinct roots.
The theorem `exists_conj_diagonal_of_isCoprime` of
`Langlands.Representation.Jacquet.CoprimeBlockConjugation`, applied to the pairwise coprime
family `Q` indexed by the finite linear order `S`, gives `B`, `P`, `h` and `d` with the first
three properties and a strictly increasing map `σ` from the blocks of `B` to `S` such that
every `d x` is a root of the image of `Q (σ (B.coordinateBlock x))`.

For each coordinate `x`, the minimal polynomial of `d x` over `F` is monic, irreducible and
divides `Q c` with `c = σ (B.coordinateBlock x)`, so its spectral value is `c`. Since Mathlib
defines `spectralNorm F E y` as the spectral value of the minimal polynomial of `y`, this says
`spectralNorm F E (d x) = c`. The valuation of `E` and the spectral norm induce the same order
(`FiniteExtension.norm_le_iff`). Coordinates in one block therefore have equal valuations,
and coordinates in blocks `j < j'` have valuations ordered as `σ j < σ j'`, which holds
because `σ` is strictly increasing.

`exists_iwahoriContraction_of_isRegularSemisimple` combines `exists_slope_conjugation` with
`exists_iwahoriContraction_of_conj_diagonal` of
`Langlands.Representation.Jacquet.SplitIwahoriContraction`, applied to `P⁻¹ * g * P`, the
closed embedding `φ`, the element `h` of the block Levi over `E` and the diagonal entries `d`.

## Source and provenance

This module supplies the parabolic subgroup attached to a regular semisimple element in
Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in *Harmonic Analysis on Reductive Groups*, Progr. Math. 101, Birkhäuser (1991),
§3, Proposition 4. There, Casselman's character formula is applied at the parabolic
determined by the absolute values of the eigenvalues. That formula uses the compact open
subgroups of Lemma 2.1 in W. Casselman, *Characters and Jacquet Modules*, Math. Ann. 230
(1977), printed p. 102. The Levi is chosen so that each block is isoclinic, meaning all
eigenvalues in a block have the same absolute value. The element then normalizes the
compact open subgroups of the Levi, and `exists_iwahoriContraction_of_isRegularSemisimple` is
the resulting statement of Casselman's Lemma 2.1 at a conjugate of `g`. The grouping by
spectral value and the use of the splitting field with its spectral norm are choices made
for this formalization. Since `spectralNorm F E` depends only on the minimal polynomial, all
roots of one irreducible factor get the same value. This is the standard fact that all roots
of an irreducible polynomial over a complete nonarchimedean field have the same absolute value.
