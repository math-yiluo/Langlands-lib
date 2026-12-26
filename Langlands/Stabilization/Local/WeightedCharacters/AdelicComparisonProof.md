# From global transfer to the adelic Levi comparison

`adelicComparison` proves `AdelicComparisonStatement`, the comparison of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.4.9, pp. 1200–1203, on the matching label pairs of an
`AdelicProperLevi`. It applies `globalTransfer`, the proof of
`GlobalTransferStatement` (the relevant case of the first proposition of
X.4.9), to the `TransferIntegral` supplied for each pair. Two lemmas
identify the two sides of that theorem with the two sides of
`Spectral.AdelicProperLevi.Values.Comparison`.

## Reduction to one pair

`Values.Comparison` asks, for every target label `l`, every
`j ∈ P.family.E V` and every source pair `p` with
`(P.family.source j).MapsTo l.val.1 l.val.2 p`, that `C.endoscopic j p`
equal `(C.invariant l).eval a`, where `a` is the coefficient row
`(P.family.source j).rows.coeff V p.1 p.2`. Since `j ∈ P.family.E V`,
`C.endoscopic j p` unfolds to `centralSum (s (.inl j)) b` with
`b y = C.source j y p`. The hypothesis of the statement gives a
`TransferIntegral` `H` with `H.StableTerms (s (.inl j)) b` and
`H.OrdinaryTerms (C.invariant l) a`, and the proof is the chain
$$
\begin{aligned}
\texttt{centralSum}\ s\ b
 &= \texttt{H.D.endoscopic H.B H.O.tree H.measure H.f}
 && (\texttt{TransferIntegral.stable\_eq})\\
 &= \texttt{H.O.ordinary H.measure H.R H.f}
 && (\texttt{globalTransfer})\\
 &= \texttt{(C.invariant l).eval}\ a
 && (\texttt{TransferIntegral.ordinary\_eq}).
\end{aligned}
$$
`globalTransfer` is applied to the data of `H` and to its fields
`compatible`, `blocks`, `converges`, `lower` and `upper`, at the test
`H.f`. The proof does not use `H.Labels`, the hypothesis
`P.Identifies s`, or the two `HEq` clauses of `StableTerms`.

## The stable side

`TransferIntegral.stable_eq` computes `centralSum s b`, the sum with
finite support over the fixed lifts `x : s.Fixed` of
`iLevi (s.D (s.project x)) s.E * b (s.project x)`. `StableTerms` gives an
embedding `e : H.P.S ↪ s.Fixed` such that every term outside its range
vanishes. The support therefore lies in the image of `univ` under `e`
(`finsum_eq_sum_of_support_subset`), and the sum is reindexed over the
translates `H.P.S` (`Finset.sum_map`). For each translate `j`,
`StableTerms` identifies the coefficient `iLevi` at `e j` with
`(H.P.G j).weight H.P.M` and `b (s.project (e j))` with the stable term
`(H.D.G j).stable H.B H.O.tree H.measure (H.D.transfer j H.f)`. The
result is the `CentreTranslates.sum` of these terms, which is
`GlobalExpansion.endoscopic`, X.4.9 (3). The sum runs over the lifts,
not over their projections: distinct lifts with the same projection each
contribute a term.

## The ordinary side

For a `LeviCharacter` `L` (here `C.invariant l`) and coefficients `a`,
`H.OrdinaryTerms L a` gives a finite set `U` containing `L.active a`, a
bijection `e : H.Λ ≃ L.Λ` of Levi indices and measurable equivalences
`q l` carrying `H.measure l` to `L.measures (e l)`, such that almost
everywhere `H.O.weight l h = L.r (e l) (q l h)` and
`(H.R l h).invariant H.f = ∑ i ∈ U, a i * L.localValue i (e l) (q l h)`.
`TransferIntegral.ordinary_eq` proves
`H.O.ordinary H.measure H.R H.f = L.eval a` in three steps.

* `L.eval a` is the sum over all indices `i` of `L.value i * a i`. A
  nonzero term has `i ∈ L.active a ⊆ U`, so the sum equals the finite sum
  over `U` (`tsum_eq_sum`).
* `H.O.ordinary` is `GlobalWeightedCharacter.value` of the rows
  `(H.R l h).invariant H.f` with the scalar factors `H.O.weight`, a finite
  sum over `l` of integrals. Reindexing this sum by `e`
  (`Fintype.sum_equiv`), changing variables by `q l`
  (`MeasurePreserving.integral_comp'`) and using the two almost
  everywhere identities (`integral_congr_ae`) turns it into
  `value L.measures L.r (∑ i ∈ U, a i • L.localValue i)`.
* Each `a i • L.localValue i` converges absolutely: this is the
  `convergence` field of `L` multiplied by `a i`.
  `GlobalWeightedCharacter.value_sum` and `value_smul` then give
  `∑ i ∈ U, L.value i * a i`.

The measures are those of `H` and `L`, related only by the given measure
preserving equivalences, and the only infinite sum, in `L.eval`, is
reduced to the finite sum over `U`.
