# Proof: KP Theorem 13.5.1 (1) for the constructed data from the supplied-data theorem

`Langlands.Geometry.Building.minimalCongruentMoyPrasadIsomorphismReduction` proves
`MinimalCongruentMoyPrasadIsomorphismReductionStatement.{u}` for an arbitrary universe `u`.
That statement, in `KPMinimalCongruentMoyPrasadIsomorphism`, is the implication

```lean
MoyPrasadIsomorphismStatement.{u} → MinimalCongruentCentralizerAxiomsStatement.{u} →
  MinimalCongruentCentralizerDoubleRootStatement.{u} → MoyPrasadLieSpanStatement.{u} →
  MinimalCongruentCentralizerIsomorphismStatement.{u} →
  MoyPrasadRootBlockIsomorphismStatement.{u} →
  CentralizerModelStatement.{u} → AffineRootGroupModelStatement.{u} →
  MinimalCongruentOrderStatement.{u} →
  MinimalCongruentMoyPrasadIsomorphismStatement.{u}
```

The theorem proves the implication only: its nine antecedents are hypotheses of the
implication, and the proof assumes none of them otherwise. In particular it does not use
the theorem `moyPrasadIsomorphismStatement` of `KPMoyPrasadIsomorphismProof`, which proves
the first antecedent, and does not import that module.

## The implemented proof

The module also proves an auxiliary lemma.

### `MoyPrasadAlternative.le_two_mul`

Each of the three alternatives `MoyPrasadAlternative F G r s` of KP §13.5 gives `s ≤ 2 * r`:

1. the first alternative contains `s ≤ 2 * r` as its second conjunct;
2. under the second, `r = r₀ + n` and `s ≤ r₀ + 2n`; after casting to `ℝ`, `linarith` with
   `0 ≤ r₀` gives `s ≤ r₀ + 2n ≤ 2(r₀ + n) = 2r`;
3. the third alternative contains `s ≤ 2 * r` as its first conjunct.

### `minimalCongruentMoyPrasadIsomorphismReduction`

Introduce the nine hypotheses `hIso`, `hAxioms`, `hDouble`, `hSpan`, `hCentralizer`, `hRoot`,
`hZ`, `hU`, `hOrder`, then the data of `MinimalCongruentMoyPrasadIsomorphismStatement`: `F`, `G`,
`P`, `hG : MoyPrasadModelStatement`, `hP : P.SatisfiesApartmentAxioms`,
`h : P.MinimalCongruentCentralizerOrder`, a point `x` of the apartment and `r s : ℝ≥0` with
`0 < r`, `r ≤ s` and an alternative `halt`. The goal is

```lean
HasMoyPrasadQuotientIso (P.minimalCongruentMoyPrasad h x r) (P.minimalCongruentMoyPrasad h x s)
  (P.moyPrasadLie hG hP h x r).toAddSubgroup (P.moyPrasadLie hG hP h x s).toAddSubgroup
```

1. **The lattices.** `hSpan` at `r` and at `s` rewrites `P.moyPrasadLie hG hP h x r` and
   `P.moyPrasadLie hG hP h x s` into `(P.lieFiltrationData hZ hU hOrder hP).lieFiltration x r`
   and `... x s`.
2. **The supplied-data theorem.** The proof applies `hIso` to `F`, `G`, `P`, the filtration
   `Zf = P.minimalCongruentCentralizerFiltration h`, the data
   `L = P.lieFiltrationData hZ hU hOrder hP`, `hP`, `x`, `r`, `s`, `0 < r`, `r ≤ s` and `halt`.
   Its conclusion is the rewritten goal: `P.minimalCongruentMoyPrasad h x t` is by definition
   `Zf.moyPrasad x t`.
3. **The hypotheses of the supplied-data theorem.**
   * The filtration axioms of `Zf` are `hAxioms F G P hP h`, and its double-root commutator
     condition is `hDouble F G P hP h`.
   * The centralizer isomorphism is `hCentralizer F G P hZ r s hr hrs halt`. Its groups
     `P.minimalCongruentCentralizerPoints t` are by definition `Zf.filtration t`, and its
     lattices `P.centralizerModelLie hZ t` are by definition `L.centralizerLie t`.
   * For a relative root `α` that is not twice a relative root, the root-block isomorphism is
     `hRoot F G P hZ hU hOrder hP x α hα r s hr hrs`, applied to the right disjunct
     `s ≤ 2 * r` given by `MoyPrasadAlternative.le_two_mul halt`. Its groups and lattices are
     those of the hypothesis of `hIso` for the same `L`.

All identifications in steps 2 and 3 hold by unfolding definitions and are checked by the
kernel without rewriting.

## Dependencies

* `Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadIsomorphism`: the target statement,
  and through its imports the antecedent statements, the constructions
  `minimalCongruentCentralizerFiltration`, `minimalCongruentMoyPrasad`, `lieFiltrationData`,
  `moyPrasadLie`, `centralizerModelLie`, and `MoyPrasadAlternative`. It is the only import.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

Source: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, Theorem 13.5.1 and its proof (printed
pp. 474–476, PDF pp. 505–507). Under conditions (1) and (3), KP assemble the isomorphism
`P_{x,r}/P_{x,s} ≅ 𝔤_{x,r}/𝔤_{x,s}` from the isomorphisms for the torus and for the root
groups. They use the product decomposition of `P_{x,r}/P_{x,s}` given by Proposition 13.2.5 (3)
and (4), and the direct-sum decomposition of `𝔤_{x,r}/𝔤_{x,s}` into the torus and root
lattices. Under condition (2), KP instead apply Proposition A.5.19 directly to `𝒢_{x,r₀}`.

The implication proved here uses the assembly route under all three alternatives. The
supplied-data theorem `MoyPrasadIsomorphismStatement` carries out the assembly.
`MoyPrasadLieSpanStatement` (KP 13.3.3) identifies its Lie side with `𝔤_{x,r}`. The
root-block component is needed only with `s ≤ 2r`, which each alternative implies. The
authors' corrections of 1 November 2024 have no entry for Theorem 13.5.1.
