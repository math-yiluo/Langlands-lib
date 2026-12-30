# Proof of the proper Levi expansions in an ordinary family

`ordinaryLeviExpansion` proves
[`OrdinaryLeviExpansionStatement`](OrdinaryLeviExpansion.md) for one
step of the recursion in James Arthur, *A stable trace formula I.
General expansions*, §10, pp. 131–136. The invariant trace \(I\) and
the smaller traces \(B_e\) are fixed. The proof constructs a unique
trace \(T\) and verifies the hypotheses of
[`geometricLeviExpansion`](GeometricLeviExpansionProof.md) on every
test. The Weyl factor in both sums is \(|W_0^M|/|W_0^G|\), as in the
passage from (10.9) to the endoscopic sum on pp. 135–136.

## The auxiliary differences

Apply `ordinaryTrace` to stability of the **full** residuals on the
smaller auxiliary groups. This constructs the unique step `B.Step I T`
and supplies the matched-test equations. Separately, `auxiliaryResiduals`
uses stability of the smaller **orbital** residuals and the given levels
to identify the lower orbital forms with those residuals.

Fix a test \(f\) and take the matched tests \(g_e\) from `AuxiliaryRows`.
In `AuxiliaryRows.comparison` the two identifications give
\[
  T.\mathrm{lowerValue}_e(g_e)-C.\mathrm{lowerForm}_{\rm orb,e}(g_e)
  = (B_e).\mathrm{residualDifference}(g_e)
  = (Y_e).\mathrm{stableSum}(g_e),
\]
where \(C\) is the coefficient family at the current setting. The last
equality is the smaller expansion supplied in `AuxiliaryRows.expansion`.
Reindex its sum by the equivalence `prime` and use `primeRatio` at each
term. This proves the expansion clause of `LeviComparison`.

## Removing Levis without correspondence

Suppose a Levi \(R\) of the quasi-split form does not come from \(G\).
Then \(G\) cannot be quasi-split, since `AuxiliaryRows.split` would
give the missing correspondence. For each datum and index over \(R\),
`AuxiliaryRows.missing` identifies the invariant row value with the
geometric form (9.1). In `GlobalLeviValue.vanish`, eliminating this
witness fixes the same twist, Levi map and test \(f\) in
`geometricForm H B σ f`. Apply the first conjunct of
[`globalVanishing`](../Vanishing/GlobalVanishingProof.md) with the
geometric induction, stable splitting and stable index of the witness.
Theorem 9.1 (pp. 114–115) thus gives zero for each row, exactly
`LeviComparison.vanishing` in the passage from (10.8) to (10.9)
on p. 135. This step uses no spectral splitting.

## The two expansions

`inner_facts` transports the conclusions of `ordinaryLevels` along
the equalities of coefficient cases and Levi systems in `InnerLevis`.
This gives support on the ordinary domain for the invariant coefficients,
`FormSupport` for the orbital forms and coverage of the extended domains.
For a stable orbital residual the coefficient criterion gives zero off
the stable basis. By `orbitalSupport`, the stable orbital domain is the
intersection of the extended domain with that basis. Hence the same
vanishing holds on the complement of the stable orbital domain within
the extended one. Together with the assumed weighted support and
nonzero proper weights this gives `WeightedInputs` at each Levi.

For quasi-split \(G\), substitute \(T.\mathrm{invariant}=I\) and the
orbital form identification from `ordinaryLevels` in the invariant
difference. The supplied `InvariantTrace` then gives `InvariantInput`.
With matching, support and the comparison above, `trace_inputs` proves
`X.Inputs T f`. Applying `geometricLeviExpansion` yields (10.3) for
arbitrary \(G\) and (10.4) for quasi-split \(G\). In the latter case,
`StableLocal` gives the identity-datum formula (10.5) and vanishing of
its right hand side on stably null tests. Substitution gives vanishing
of the residual difference there.

Uniqueness follows by forgetting the expansion clauses and using the
uniqueness of the trace step in `ordinaryTrace`.
