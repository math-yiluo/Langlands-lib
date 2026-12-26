# Proof of restriction at exponent zero

`initialCut` proves `InitialCutStatement` for the bounded-table form of
the unitary calculation in AGIKMS, Lemma 7.2.2(2).

`column` evaluates the linear combination defining `retained` on a
single basis vector. `power` inducts on the number of applications. In
the successor step the final degree bound implies that the first column
is retained. Expand that column as the finite sum of its individual
coordinates. Every label in the support has the prescribed next degree
and is still eligible, so the induction hypothesis applies to each
coordinate after factoring out its multiplicity.

For `commute`, `AubertDerivative.of_multiplicity` reduces the claim to
one coefficient at a time. The permutation preserves the test defining
the column. In the positive case the coefficient comparison follows by
applying the full commutation relation to a basis vector. In the other
case both coefficients vanish.

`Full.fits` uses the converse information furnished by a constituent
lying in the family. If the label of $t$ occurs in the full column at
$s$, then `Data.raises` gives $\deg t=\deg s+\mathrm{step}$, and the
bound of `Full` on the family gives $\deg t\le\mathrm{cap}$. Hence the
full column at $s$ is retained. This proves agreement whenever a family
constituent occurs and transports pair removal to the restricted
operator. Agreement on
nonzero retained columns follows directly from `column`. The restriction
and multiplicity conditions hold on the columns kept by the test, and
are vacuous or immediate on the others. `Full.unitary` uses these facts,
keeping the derivative identity for the full operator.

Finally, a nonzero retained column certifies eligibility and the degree
bound. For a length-one occurrence eligibility also follows from the
presence hypothesis. These observations supply the two fields of
`InitialBranch.Line`. The new-pair comparison uses the given occurrence
in its own family and exactly the same full induction as `Full.unitary`.
