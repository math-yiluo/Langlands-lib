# The ordinary geometric comparison and expansion

`OrdinaryGeometricComparisonStatement` combines the two geometric inductions
of James Arthur, *A stable trace formula I. General expansions*, §§7–10.
It uses §2 for the invariant expansion, §5 for transfer, §7 for the
coefficient recursion, §§8–9 for the unit transfers and the missing Levi
terms, and §10, pp. 130–141, for Theorem 10.1, Proposition 10.3 and
Corollary 10.4. The assertions about the full trace after substitution of
the orbital term and the split rank-one case are derived consequences.

## Common data and hypotheses

Fix an ordinary family over a number field, a solution of its coefficient
recursion and compatible Levi and level data. `OrdinaryFamily.Inputs` uses
the invariant distributions and their scalar expansions on the geometric
Hecke tests, local normalizations and the realized endoscopic data with
transfer, boundedness and preservation of global parts. `Levels` supplies
(2.8) and the compatibility of induction and restriction. The same
coefficients are used for the orbital terms and the full traces. Two sets
of settings are distinguished.

* On $Q$ use `StableLevels.LocalInputs` of `OrdinaryLevelInduction`, with
  the chosen stable functions, the local product, transfer and Levi row
  data and the smaller elliptic inputs there. Assume `Products`, the
  restriction of the semisimple supports of products and the stable
  first-factor condition. At each proper auxiliary group require membership
  in $Q$ and `GlobalOne`, the elliptic comparisons for the group and its
  proper Levis at sufficiently large sets of places.
* On $P\subseteq Q$ specify the invariant full traces and weighted rows
  (`TraceData`). The set $P$ is closed under proper auxiliary groups. Use
  the invariant trace expansion in the quasi-split case, support of the
  weighted terms and `Rows` for the orbit and local identifications of
  (10.8)–(10.9), including the geometric forms of §9 at missing Levis.
  The inner Levi system at each proper Levi must come from a member of
  $Q$ satisfying `GlobalOne`. Its proper datum weights must be nonzero.
  On each proper auxiliary group in this recursion require `StableLocal`,
  including vanishing for proper data.

The proper auxiliary steps include the quasi-split step at equal derived
dimension from a group that is not quasi-split. The usual place range is
$V\supseteq V_{\rm ram}\cup V_{\rm fund}$. To omit a place in this union,
`LocalInputs` requires including it among the extra places and supplying
the corresponding local inputs for the enlarged levels using that place.
The two exceptional sets remain distinct.

## Results

For each member of $Q$ one obtains (10.10) and (10.11), with the specified
stable functions and a common threshold on each stable semisimple part.
Under `GlobalOne` at that member, `GlobalOnePrime` gives the orbital
coefficient comparisons, equality of the endoscopic and invariant orbital
forms, stability of the quasi-split orbital residual and the partwise
statements in `PartComparison`.

There is a unique solution of the trace equations on $P$. It satisfies
(10.1)–(10.4) and, under `StableLocal` at a quasi-split member, (10.5).
These conclusions use the smaller elliptic comparisons listed above.
Under `GlobalOne` at the member itself, the endoscopic trace has the
supplied invariant orbital distribution as its orbital term. At a
quasi-split member with `StableLocal`, the full residual is then stable
and equals the orbital residual plus the identity-datum sum.

For the split $SL_2$ presentation `SL2Diagonal`, with trivial central data
and diagonal Levi $M$, `RankOne` identifies the weighted orbital, transferred
and stable terms. The full invariant trace and the residual are each their
respective orbital term plus one half of that common stable expression.
The ambient Weyl group has order two. Its denominator enters through
$|W_0^M|/|W_0^G|$ as counted on pp. 135–136, correcting the product printed
in (10.3) on p. 131. This calculation does not require `StableLocal` on
$SL_2$ itself.
