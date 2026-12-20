# Actual Jacquet operators of a packet table detect the first derivative

Source context: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Definition C.2.1 and the proof of Lemma 7.2.3, p. 125. The first
derivative `D_{ρ|·|^x}(π)` is nonzero exactly when some constituent `ρ|det|^x ⊠ τ` occurs in the
semisimplified Jacquet module of `π` along a maximal parabolic.

## Content

The module `Langlands.Endoscopy.CoTempered.TableJacquet` lets Jacquet operators `jac ρ d` on a
packet table count Jordan–Hölder multiplicities (`TableJacquetData.Actual`). The module
`Langlands.Endoscopy.CoTempered.TableOccurs` proves that a positive count gives an occurrence.
This module proves the converse and puts the two directions together as
`JacquetSpectrum.DetectsFirst` for the table spectrum `tableSpectrum`.

### Auxiliary facts

- `isIrreducible_right_of_tprod A B`: if the tensor product `B ⊗ A` of two representations of a
  monoid, with the action `g ↦ B(g) ⊗ A(g)`, is irreducible, then `A` is irreducible.
  - `B` is nontrivial: otherwise `B ⊗ A = 0`, and the zero representation is not irreducible.
  - `S ↦ B ⊗ S` (`TensorFiltration.leftTensorImage`) is an order embedding of subrepresentations
    of `A` into those of `B ⊗ A` that keeps `⊥` and `⊤`, so `A` has exactly two
    subrepresentations.
- `IsDetTwist.nonempty_equiv`: if `ρ ≅ ρ₀ ⊗ |det|^s`, `σ ≅ σ₀ ⊗ |det|^s` and `ρ₀ ≅ σ₀`, then
  `ρ ≅ σ`.

### Hypotheses on the table

- `TableAdmissible B`: every irreducible smooth representation of the group of every
  `H : B.C.G` is admissible. The classes `B.S.Irr H` are irreducible admissible classes, so this
  is what lets an irreducible representation `τ` of a Levi factor be named by a label of the
  table. For reductive `p`-adic groups this is the theorem of Jacquet and Bernstein that
  irreducible smooth representations are admissible.
- `TableJacquetData.LeviMatch D H C`, for parabolics `C` on the group of `H`:
  - `maximal`: every parabolic `P = levi H n H'` with `n > 0` is a maximal proper parabolic
    of `C`, and `C` gives it the Levi decomposition `P.toClassicalLevi`.
  - `table`: every maximal proper parabolic `Q` of `C` arises this way, with the Levi
    decomposition of `C` equal (heterogeneously) to `P.toClassicalLevi`.

  For a classical group these are the standard maximal parabolics with Levi factor
  `GL_n × G'`.
- `TableJacquetData.AttachedRank D attached`: the representations `attached ρ n ρ₀` of a class
  `ρ` live on `GL_n` with `n = D.rank ρ > 0`, and any two of them are isomorphic. Under the
  local Langlands correspondence for `GL_n`, `attached ρ` is the unitary supercuspidal of
  `GL_{dim ρ}` attached to an irreducible representation `ρ` of the Weil group.

### Detection

Assume `D.Actual jac`, `D.SegAttached T attached` (the segment `seg ρ d` is `ρ₀|det|^x` for an
attached unitary supercuspidal `ρ₀` and `x = (d - 1) / 2`), `D.AttachedRank attached` and
`TableAdmissible B`.

- `TableJacquetData.jac_ne_zero_of_occursTwist`: let `P = levi x.1 n H'` with `n > 0`, and
  suppose that `L = P.toClassicalLevi` satisfies
  `L.OccursTwist T (model x) (attached ρ L.k) ((d - 1) / 2)`. Then
  `jac ρ d (single x 1) ≠ 0`. The proof:
  1. The occurring `ρ' ⊠ τ` has `ρ' ≅ ρ₀'|det|^x` with `ρ₀'` attached. By `AttachedRank`,
     `n = rank ρ` and `ρ₀' ≅ ρ₀`, so `ρ' ≅ seg ρ d`.
  2. `τ` is irreducible by `isIrreducible_right_of_tprod`. By `TableAdmissible` it has a class
     `u' ∈ B.S.Irr H'`, and its model is isomorphic to `τ`.
  3. By `Actual`, the coefficient of `(H', u')` is the Jordan–Hölder multiplicity of
     `seg ρ d ⊠ model u'` in the normalized Jacquet module `J` of the model of `x` along `P`.
  4. The occurrence gives a subrepresentation `S ⊆ J` and a surjection from `S` onto
     `ρ' ⊠ τ`. Composed with the isomorphism `ρ' ⊠ τ ≅ seg ρ d ⊠ model u'`, this is a nonzero
     map from `S` to an irreducible representation.
  5. `jordanHolderSubobjectSimpleMapDetection` then gives a positive multiplicity in `S` that
     is bounded by the multiplicity in `J`, so the coefficient is positive.
- `TableJacquetData.jac_ne_zero_iff`: under `LeviMatch x.1 C`, `jac ρ d (single x 1) ≠ 0` holds
  if and only if `C.OccursTwist T (model x) (attached ρ) ((d - 1) / 2)`.
  - Forward: a nonzero coefficient gives an occurrence of `seg ρ d ⊠ model u'` by
    `TableJacquetData.exists_occurs_of_coeff_pos`. `LeviMatch.maximal` makes its parabolic
    maximal in `C`, and `SegAttached` supplies the twist.
  - Backward: `LeviMatch.table` identifies the parabolic of the occurrence with a parabolic of
    `levi`, and `jac_ne_zero_of_occursTwist` applies.
- `TableJacquetData.detectsFirst`: for `z : TableOcc B` and parabolics `C` on the group of its
  label with `LeviMatch`, `(tableSpectrum B L hcode jac).DetectsFirst z C T attached π` holds,
  where `π` is the model of the label of `z`.

## Scope

`TableAdmissible`, `LeviMatch`, `AttachedRank`, `SegAttached` and `Actual` are hypotheses about
the actual groups and representations of the table. They are not derived here.
