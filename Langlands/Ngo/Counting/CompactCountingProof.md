# Quotient counts and refinement from one compact support realization

The theorem `Langlands.Ngo.Counting.compactCounting` proves the
conditional statement
[`CompactCountingStatement`](CompactCounting.md), the simultaneous form
of the counting and refinement formulas of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§8.1.1–6 and 8.1.9–13, pp. 136–140. Its
premise [`CompactRealizationStatement`](CompactRealization.md) remains
a hypothesis: the proof constructs no realization and uses no property
of one beyond the four properties the premise provides.

## Choosing the realization once

Fix a prime \(\ell\) and a finite field \(k\) with the characteristic
hypotheses of the statement. The premise at \(\ell\) and \(k\) gives a
`CompactExtension` \(E\) with `E.AgreesOnSeparated` and
`E.HasLocalization`, and an `EtalePullback` \(T\) of \(E\) with
`T.AgreesOnSeparated` and `T.HasLocalization`. The proof takes these six
data together, once, before any group, scheme, stack, lattice or
character is chosen, and returns \(E\), \(T\) and the four properties as
the first part of the conclusion.

## The four conclusions

Each predicate of `CompactCounting` is the conclusion of a Library
theorem specialized to \(\ell\), \(k\) and the fixed data.

* `SchemeCounts E` is the conclusion of `finiteTypeTrace`
  ([`FiniteTypeTraceProof`](FiniteTypeTraceProof.md)) applied to
  \(E\) and its two properties.
* `LatticeCounts E` is the conclusion of `finiteTypeLattice`
  ([`FiniteTypeLatticeProof`](FiniteTypeLatticeProof.md)) applied to
  \(E\) and its two properties.
* `CoarseCounts E` is the conclusion of `finiteTypeDM`
  ([`FiniteTypeDMProof`](FiniteTypeDMProof.md)) applied to \(E\) and
  its two properties.
* `RefinementComparison E T` is the conclusion of `finiteTypeTransfer`
  ([`FiniteTypeTransferProof`](FiniteTypeTransferProof.md)) applied to
  \(E\), \(T\) and the two properties of \(T\).

`LatticeCounts E` and `RefinementComparison E T` are word for word the
conclusions of `FiniteTypeLatticeStatement` and
`FiniteTypeTransferStatement` at these data. `SchemeCounts` and
`CoarseCounts` write some parts of the conclusions in expanded form,
and the expanded forms agree with the original ones by definition.

* In the first part of `SchemeCounts`, the condition
  `∀ i v, (F i v).val = E.F X i v.val` is the definition of
  `E.IsCharacterFrobenius`. The product of
  `Nat.card (FixedKernel c (σ ^ n))` with the weighted cardinality of
  `DegreeTwists k G a n` for `twistWeight`, with Frobenius
  `pointFrobenius k X ^ n` on the points, is the definition of
  `degreeMass`; the two proofs of invariance of the weight are equal as
  proofs of a proposition. The alternating sum of the traces of
  \(F_i^n\) is the definition of `E.degreeCharacterTrace` at \(n\).
* In the second part of `SchemeCounts`, the sum over the skeleton of
  \(\kappa(\mathrm{cl}(x))/|\operatorname{Hom}(x,x)|\) is the
  definition of `weightedCard` for `torsorWeight k G cl κ`.
* In both parts of `CoarseCounts`, the product of
  `Nat.card (FixedKernel c (σ ^ n))` with the weighted cardinality of
  `A.Twists n` for `A.weight` is the definition of
  `GeometricStackAction.degreeMass`.

The theorem is therefore a single anonymous constructor, and Lean checks
its components against the predicates by unfolding these definitions.
The universe level \(v\) of the coefficient fields \(K\) in
`LatticeCounts` and `CoarseCounts` is passed to `finiteTypeLattice` and
`finiteTypeDM`.

The proof uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.
