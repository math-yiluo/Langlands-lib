# The supercuspidal stratum upper bound from maximal simple types: proof

`Langlands.Henniart.UpperBoundReduction.supercuspidalStratumUpperBoundReduction` proves
`Langlands.Henniart.SupercuspidalStratumUpperBoundReductionStatement` at its universe
parameters `uK`, `uV` and `uT`. Given the four Bushnell–Kutzko statements

- A1, `BushnellKutzko.SupercuspidalClassMaximalTypeStatement`: every supercuspidal class
  contains a maximal simple type of positive level or of level zero;
- A2, `BushnellKutzko.SupercuspidalClassTypeInvariantsStatement`: a contained type of
  positive level `m` with parameter `t` gives torsion number `(k + 1) / t` and Swan exponent
  `m * ((k + 1) / t)`, and a contained level-zero type gives torsion number `k + 1` and Swan
  exponent `0`;
- A3, `BushnellKutzko.SupercuspidalClassConjugateTypeTwistStatement`: classes containing
  conjugate types are unramified twists of each other;
- Q3, `BushnellKutzko.GLMaximalSimpleTypeLabelBoundStatement`: maximal simple types have
  labels in `extendedLabelSet m t (N / t) q` with `e = 1` (positive level) or in
  `degenerateLabelSet N q` (level zero), and equal labels give conjugate types;

it proves `SupercuspidalStratumUpperBoundStatement`: for every prime `p`, every
`K : PadicField p` and all `k s f : ℕ`, the refined orbit stratum
`Numerical.supercuspidalRefinedStratum K k s f` has `encard` at most
`Numerical.polarPartCount q (k + 1) f s`, where `q` is
`K.canonicalTopologicalData.residueCardinality`.

The argument is the counting of Remark `rem:upper` of the numerical local Langlands route
note (registered as `operator-numerical-llc-route-2026-11-16`), using Lemma `lem:BKlabels`
of that note for the count of labels. Only the upper-bound halves of the Bushnell–Kutzko
results behind A1–A3 and Q3 are used.

## The proof

Fix `p`, `K`, `k`, `s`, `f`, write `S` for the stratum and `N = k + 1`, and use the
canonical topology, valuative relation and local-field structure of `K`.

1. *Representatives.* Every orbit `c ∈ S` is the unramified orbit of a class `π c` with
   Swan exponent `s` and torsion number `f`; these are chosen with `choose`. If
   `supercuspidalUnramifiedTwist K k z (π c) = π c'` for some `z`, then `c = c'`, because
   `PadicSupercuspidal.unramifiedOrbitClass_twist` says that a twist has the same orbit
   (the lemma `twist_eq` records that the basis twist acts by
   `supercuspidalUnramifiedTwist`, definitionally).
2. *Uniqueness of the Swan exponent.* `swan_unique` shows that `HasSupercuspidalSwan K π s`
   determines `s`, by injectivity of the coercion `ℕ → WithTop ℕ`.
3. *Empty stratum.* If `S` is empty its `encard` is `0`. Otherwise fix an orbit `c₀ ∈ S`.
4. *Level zero, `s = 0`.* By A1, each `π c` contains a positive-level type or a level-zero
   type; a positive-level type would give, by A2 and step 2, `0 = m * (N / t)` with `m ≥ 1`
   and `N / t ≥ 1`, which is impossible. So each `π c` contains a level-zero type `x c`, and
   A2 applied at `c₀` gives `f = N`. The map `c ↦ L₀ (x c)` into
   `degenerateLabelSet N q`, with `L₀` from Q3, is injective: equal labels give conjugate
   types (Q3), hence an unramified twist between the classes (A3), hence equal orbits
   (step 1).
5. *Positive depth, `s ≥ 1`.* By A1 each `π c` contains a type of some positive level `m`
   with parameter `t ∣ N`; the level-zero alternative is excluded because A2 would give Swan
   exponent `0`. A2 and step 2 give `N / t = f` and `m * f = s`. The data at `c₀` give
   `1 ≤ f`, `f ∣ N` and `f ∣ s`; then for every `c`, `t = N / f` (`Nat.div_div_self`) and
   `m = s / f` (`Nat.mul_div_cancel`), so every `π c` contains a type `x c` of
   `glMaximalSimpleTypesAt N K.Carrier (N / f) (s / f)`. Q3 at `t = N / f`, `m = s / f`
   gives labels in `extendedLabelSet (s / f) (N / f) (N / (N / f)) q` with `e = 1`; since
   `N / (N / f) = f`, the labels lie in
   `{y ∈ extendedLabelSet (s / f) (N / f) f q | y.1.e = 1}`. As in step 4 the label map on
   `S` is injective, now using the positive-level alternative of the hypothesis of A3.
6. *Count.* The residue cardinality `q` is a prime power (`residueCard_isPrimePow`, from
   `residueCardinality_eq_pow` and `residueDegree_pos`). The residue cardinality `Nat.card`
   of the residue field that Q3 uses, formed with the canonical valuative relation, is `q`
   by definition (`residueCard_eq`). `Langlands.Henniart.bushnellKutzkoLabelCount` with
   `n = N` gives the cardinalities of the label sets: `polarPartCount q N f (f * (s / f))`
   for the positive-depth set, which is `polarPartCount q N f s` since `f ∣ s`, and
   `polarPartCount q N N 0` for `degenerateLabelSet N q`. The bound follows from
   `ENat.card_le_card_of_injective`, since `S.encard` is `ENat.card S` by definition.

No additive character and no lower bound is needed.

## Auxiliary lemmas

The namespace `Langlands.Henniart.UpperBoundReduction` also holds `residueCard_eq`,
`twist_eq`, `swan_unique` and `residueCard_isPrimePow`, described above.
