# The change of `a`-data: `Δ_II` (Langlands–Shelstad Lemma 3.3.C) and the reduction

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §3.3, Lemma 3.3.C (p. 24), and the proof of Theorem 3.7.A (p. 28).

The module `Langlands.Endoscopy.TransferFactor.ADataChangeReduction` proves Lemma 3.3.C for the
factor `deltaII` of `Langlands.Endoscopy.TransferFactor.Toral`. From it, the module proves
`DeltaZeroADataChangeReductionStatement` (module `Langlands.Endoscopy.TransferFactor.ADataChange`)
as the theorem `deltaZeroADataChangeReduction`.

## Lemmas on Galois orbits, χ-data and `a`-data

These lemmas are for a representation `ρ` of `Aut(K/F)` on a lattice `X`.

* `mem_orbits`: the orbits of a finite set `S` are the classes of its elements.
  `exists_galois_eq_out`: the representative `Quotient.out` of the orbit of `β` is a Galois
  conjugate `ρ σ β`. `out_mem_of_galois_stable`: for a Galois-stable `S`, the representative of
  an orbit of `S` lies in `S`.
* `IsSymmetric.galois`, `isSymmetric_galois_iff`, `isSymmetric_neg_iff`: being symmetric (some
  `σ` has `σα = -α`) is invariant under Galois conjugation and under negation. For the first,
  `στσ⁻¹` sends `σα` to `-σα` when `τ` sends `α` to `-α`.
* `mem_rootFieldUnits_neg`: `F_{-α}^× = F_α^×`, since `σ(-α) = -α` if and only if `σα = α`.
* `IsChiDatum.map_one`, `IsChiDatum.map_inv`: the characters `χ_α` of χ-data take `1` to `1`
  and inverses to inverses on `F_α^×`. Both follow from multiplicativity (`IsChiDatum.map_mul`).
* `IsADatum.div_galois`, `IsADatum.div_neg`, `IsADatum.div_mem`: for two `a`-data `a`, `a'`
  (`IsADatum`) and a root `α`, the ratio `b_α = a'_α / a_α` satisfies `b_{σα} = σ(b_α)` and
  `b_{-α} = b_α`, so it lies in `F_α^×`. These are the facts LS recall after Lemma 3.2.C (they
  give `b_α ∈ F_{±α}^×`).

## `chiValue_rootArgument_aDataChange`

This is the change of one term of `Δ_II`. Let `a`, `a'` be `a`-data and `χ` χ-data for `R`, and
let `t` be a rational point (`IsRationalPoint`). Then for `α ∈ R`,

`χ_α((α(t) - 1)/a'_α) = χ_α((α(t) - 1)/a_α) · χ_α(b_α)⁻¹`,

with `chiValue` (value `0` at `0`). The proof writes `(α(t) - 1)/a'_α = (α(t) - 1)/a_α · b_α⁻¹`.
If `α(t) = 1`, both sides are `0`. Otherwise `(α(t) - 1)/a_α` lies in `F_α^×` by
`rootArgument_galois`, and so does `b_α⁻¹`. Multiplicativity of `χ_α` on `F_α^×` and
`IsChiDatum.map_inv` give the formula.

## `deltaII_aDataChange` (LS Lemma 3.3.C)

Assume that `R \ RH` is stable under the Galois action and under negation. Then

`deltaII ρ R RH a' χ t = deltaII ρ R RH a χ t · (aDataChangeFactor ρ R RH χ a a')⁻¹`.

The proof follows LS. First, the representative of each orbit of `R \ RH` lies in `R \ RH`. So
by the term formula, `Δ_II` is multiplied by `∏_O χ_α(b_α)⁻¹` over all orbits `O` outside `H`
(`Finset.prod_mul_distrib`). This product splits into the symmetric and the asymmetric orbits
(`Finset.prod_filter_mul_prod_filter_not`). The symmetric part is `aDataChangeFactor`.

The asymmetric part is `1` by `Finset.prod_involution`, with the involution `O ↦ -O`, the class
of `-α` for the representative `α` of `O`:

* `-O` is again an asymmetric orbit outside `H`, by `isSymmetric_galois_iff` and
  `isSymmetric_neg_iff`;
* `-O ≠ O`, because `-O = O` would make `O` symmetric;
* `-(-O) = O`;
* the terms of `O` and `-O` multiply to `1`. Let `β = ρ τ (-α)` be the representative of `-O`.
  Then `b_β = τ(b_{-α})`, and the Galois condition of χ-data gives
  `χ_β(b_β) = χ_{-α}(b_{-α})`. Next, `b_{-α} = b_α` and `χ_{-α} = χ_α⁻¹` on `F_α^×`. Together
  this is LS's identity `χ_α(b_α) χ_{-α}(b_{-α}) = 1`.

## `deltaZeroADataChangeReduction`

This theorem proves `DeltaZeroADataChangeReductionStatement`. Let `c` and `{ c with aData :=
aData }` be admissible choices. The factor `deltaZero` is the product
`Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV` (`Langlands.Endoscopy.TransferFactor.Relative`). Of its five
terms, `Δ_III₁`, `Δ_III₂` and `Δ_IV` do not involve the `a`-data, so they agree for the two
choices by definition. For the other two terms, let `X` be the `aDataChangeFactor` of the roots
`R = rootFinset K c.inclusion`, the roots `RH = rootFinsetFrom K c.inclusion c.inclusionH
c.embedding` from `H`, the χ-data `c.chi` and the two `a`-data. Then:

* `Δ_I` for `aData` is `Δ_I` for `c.aData` times `X`, by the hypothesis
  `DeltaIADataChangeStatement` (LS Lemma 3.2.C);
* `Δ_II` for `aData` is `Δ_II` for `c.aData` times `X⁻¹`, by `deltaII_aDataChange` (LS Lemma
  3.3.C). It is applied at the point `pointValues F K c.torus (pointImage c.embedding c.point)`,
  which is rational by `isRationalPoint_pointValues`, with the `a`-data and χ-data conditions
  of the two admissible choices.

So the two products agree. The hypotheses of `deltaII_aDataChange` on `R \ RH` come from the
choice `c`:

* `R` is the range of the roots of the root datum `c.rootDatum` (field `rootDatum` of
  `IsQuasiSplitChoice`, through `IsRootDatumOf`). So the root set is finite, and it is stable
  under negation (`RootPairing.neg_mem_range_root_iff`).
* `RH` is the range of the roots of `c.rootDatumH` (field `rootsH`). So it is stable under
  negation.
* `R` is Galois-stable by `mem_roots_galois_iff`, and `RH` by `rootFinsetFrom_galois`. Hence
  so is `R \ RH`: if `σα ∈ RH` then `α = σ⁻¹(σα) ∈ RH`.
