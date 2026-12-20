# Proof of AGIKMS Lemma 6.4.3 for the selected standard module

`Langlands.Endoscopy.CoTempered.selectedStandard` proves
[`SelectedStandardStatement`](SelectedStandard.md), the form of Lemma 6.4.3 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 112–114,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, stated
there. The theorem identifies the image in the maximal induction and computes
the top action on the selected standard module. It takes the nonvanishing of
the restricted reordering map, the multiplicity hypotheses and the staged
operator identities as inputs.

Multiplicities are Jordan–Hölder multiplicities
(`HasJordanHolderMultiplicity`). The proof uses the short exact sequence
decomposition `jordanHolderShortExactDecomposition`, the additivity
`jordanHolderShortExactAdditivity`, the transport
`equivJordanHolderMultiplicityTransport`, the count of an irreducible
representation in itself `irreducibleMultiplicity`, and uniqueness
`HasJordanHolderMultiplicity.unique`.

## Auxiliary results

The namespace `SelectedStandardProof` contains the multiplicity arguments.
For an injective intertwining map `A → B`, `count_le_of_injective` bounds the
multiplicity of `τ` in `A` by its multiplicity in `B` by decomposing `B` along
the range and its quotient. `count_self` gives multiplicity one for `τ` in
an equivalent irreducible representation. The map `inclusion` and its
injectivity proof `inclusion_injective` let us compare subrepresentations.

The key lemma `range_count_one` applies when `τ` occurs once in `ρ` and the
kernel of an intertwining map `q` out of `ρ` has multiplicity zero for `τ`
and contains every proper subrepresentation. For any nonzero intertwining
map `f` out of `ρ`, its kernel is proper, hence contained in the kernel of
`q`. It therefore has multiplicity zero for `τ`. Decomposing `ρ` along the
kernel and range of `f` gives multiplicity one in the range.

`StarMaps.TopStages.top_into` shows that if `T.glOp = 1` and `T.midOp` acts on the
image of `T.ι` by a scalar `c`, then `M.top (M.into v) = c • M.into v`. Under
`T.view` both sides become `(1 ⊗ T.midOp) ∘ (id ⊗ T.ι)` and
`c • (id ⊗ T.ι)` applied to `T.viewStd v x`. They agree on pure tensors and
hence everywhere, and `T.view` is injective.

## The proof

Let `q` be the quotient map of `D.LargestProper` and `r` the retraction of
`D.incl` carried by `StarData`. `π` is irreducible, as the chosen model of an
irreducible class.

1. *Counts.* The kernel of `q` has count zero, from the decomposition of the
   standard module (count one) along `q`. The quotient of `M.P₂` by the given
   complement `S` of the range of `M.into` is equivalent to the standard module,
   so additivity over `S` (count zero) gives count one for `M.P₂`, and the
   transfer hypothesis gives count one for `C.P₁`. Decomposing `C.P₁` along
   `C.quotient`, and bounding the count of `D.I` below by one through
   `D.incl`, the kernel of `C.quotient` has count zero and `D.I` has count one.
   Decomposing `D.I` along `r`, the kernel of `r` has count zero.
2. *Nonvanishing.* Put `Φ = C.quotient ∘ C.reorder ∘ M.into`, which equals
   `M.vertical ∘ M.into` because `M.vertical = C.vertical`. If `Φ` were zero,
   the range of `C.reorder ∘ M.into`, which has count one by `range_count_one`
   and the nonvanishing hypothesis, would lie in the kernel of `C.quotient`,
   of count zero. This contradicts `count_le_of_injective`.
3. *Splitting.* We have `Φ v = D.incl (r (Φ v))` for every `v`. Otherwise
   `Φ - D.incl ∘ r ∘ Φ` is not identically zero, so its range has count one,
   but the range lies in the kernel of `r`, of count zero.
4. *Surjectivity.* By steps 2 and 3, `r ∘ Φ` is not zero, so its range is a
   nonzero subrepresentation of the irreducible `π`, hence everything. So
   `M.vertical ∘ M.into = D.incl ∘ (r ∘ Φ)` with `r ∘ Φ` surjective, and the
   two ranges agree.
5. *Top action.* At even `D.b`, `T.midOp = 1` and `top_into` with `c = 1`
   applies. At odd `D.b`, the tempered relation for `τ` gives `top_into` with
   `c = D.residualValue`.

In step 3 the retraction supplies the complement of the distinguished copy
of `π`, which is all the proof needs from the semisimplicity of $I_P(\pi_M)$
used in the source.
