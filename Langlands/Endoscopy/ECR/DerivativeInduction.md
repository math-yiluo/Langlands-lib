# A conditional proof of the distinguished-element equation by single derivatives

`DerivativeFamily.star` proves the equation of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Proposition 5.1.2](https://arxiv.org/abs/2410.13504v3) under explicit packet closure and rank assumptions. The parameter in `SignOccurrence` has the two special linear factors exchanged. Thus the old pairing is evaluated at the element from the even Arthur lengths of the exchanged parameter, while the parameter sign is computed from its infinitesimal Weil multiset. This is the equation that `WeilAubert.ofDerivatives` uses to construct the `pairing` field.

## Hypotheses

`allows` specifies the family of old packet occurrences used in the induction. Each has compatible tensor presentations. A rank on representation labels must give the representation sign as $(-1)^{\mathrm{rank}}$. The intended rank in §4.4 is the dimension of the split center of a minimal standard Levi with nonzero Jacquet module on the connected group. For full even orthogonal groups the sign comes from restriction to the identity component. In particular the rank can be one for split $\mathrm{SO}_2$ as in Example 4.4.1. Zero rank is required here only for the discrete case satisfying the predecessor and initial sign conditions.

For each applicable reduction the family must contain a smaller member with the indicated surviving generators, lengths and rank difference.

* Removing both halves of the non-good part costs the length of one half of the infinitesimal multiset. Removing two occurrences of a repeated good block costs one copy of its length. These are the two uses of the first reduction in §5.2.
* For discrete data one may lower a length above two by two when its value agrees with that of its predecessor, if present. One may remove a length two with value one. In each case the rank decreases by one. These are the multiplicity-one consequences needed from Theorem C.4.3, with the generator correspondence of Proposition C.4.1 and the cuspidal support change from induction by one supercuspidal twist.

## Proof

`ratio` converts addition of ranks into multiplication of signs. `reduce` first tests for non-good and repeated blocks. For the latter the component quotient identifies the values, and half the sum of the lengths is one copy of the length. On discrete data `derivative_or_reduced` gives either one of the two derivative steps or the predecessor and initial sign conditions of Corollary C.4.5. In the last case `Reduced.chains` and the zero-rank hypothesis give `Terminal`.

The proof uses one derivative at a time in place of grouping successive derivatives into longer inductions as in §5.2. A collision after lowering is allowed because the induction handles repetitions. The `Retains` lemmas supply `SignData.Step`, and `star_of_reductions` uses strict descent of the constituent count and the chain calculation of §5.3. The construction of the family from tempered character relations, the rank facts and the virtual character identity for Aubert duality remain representation-theoretic inputs.
