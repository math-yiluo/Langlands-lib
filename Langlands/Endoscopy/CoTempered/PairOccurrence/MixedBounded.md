# Even Jacquet strings with a full pair occurrence

`PairOccurrence.MixedBounded.Models` uses the [standard and negative model](../MixedBounded.md) for each pair linked by the full induction column.

This is an intermediate comparison for AGIKMS §7.6, pp. 132–137, using the even predecessor in Theorem C.4.4(2). In case (4c) of Lemma 7.2.3 let $d=2x+1$, $t=2y+1$ and $m=2+2l$ be the bottom multiplicity. Fix a table of Jacquet operators with top derivative data, a family $A$ closed under full positive derivatives, and an occurrence $σ$ of parameter $φ$ in this family. Write

$$ψ=φ-m[(ρ,d)]+2l[(ρ,d-2)]$$

with terms of length zero omitted. Take an `InitialBounded.Segment` at $(ρ,d)$, separation of generator labels at each family parameter, and multiplicity at most one for the shorter pair induction on columns whose output weight fits the bound. The Jacquet operators count actual multiplicities. For missing blocks of length at least two assume the stable transfer vanishing `AbsentTransfer` on each row. At the higher chain lengths assume the cuspidal derivative law and commutation with the positive induction $I$.

`PairOccurrence.MixedBounded.Models` concerns the two-copy member $s$, the member $b$ with all bottom blocks removed, and a member $τ$ at $ψ$. It is required when $s$ occurs in the full pair induction from $b$, the $l$ full pair inductions from $s$ give $σ$ and the $l$ shorter inductions from $b$ give $τ$, both as singletons. `Model` fixes the two residual groups by their Levi routes from $s$ and $σ$. It assumes reciprocity into a negative induction, preservation of inclusions, realization of shorter induction on singleton columns, reordering at $τ$, MVW exchange and exclusion of tempered subrepresentations on the negative side. For each possible tail at $ψ$ in the family, the $I$ column splits into the standard head and a nonnegative sum of tempered occurrences at $ψ+[(ρ,d)]+[(ρ,d-2)]$, with the same zero-length convention.

`PairOccurrence.MixedBoundedStatement` gives Jacquet vanishing at all missing blocks on the chosen line of the table. It produces `MixedTail.FamilyData` with scope exactly $A$ together with `MixedString.FamilyData` for that choice. These conclusions supply the predecessor, the standard comparison, and the higher multiplicity and vanishing conditions used to follow the string. The assertion is conditional on the local comparisons above.
