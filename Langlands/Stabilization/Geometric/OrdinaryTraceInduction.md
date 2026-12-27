# A coherent trace family for the geometric expansions

`OrdinaryTraceInductionStatement` iterates the induction step of Arthur,
*A stable trace formula I. General expansions*, §10, pp. 130–136,
Theorem 10.1 and the subsequent remark. The uniqueness assertion for the
whole family and the stability criterion below are consequences of the
recursion and (10.4)–(10.5).

Fix a solution of the ordinary coefficient recursion, with the hypotheses
of `OrdinaryFamily.Inputs` and compatible levels. Let $P$ be a set of
settings closed under the proper auxiliary groups used at each member.
This includes the quasi-split step of equal derived dimension for a source
that is not quasi-split, when that step occurs. On $P$, `TraceData`
specifies the invariant linear forms and the local weighted distributions
on the proper Levis. The same data at a smaller setting are used each time
it occurs.

## Hypotheses

* At every setting use the inner Levi identifications of `InnerLevis`,
  including nonzero proper datum weights and orbital residual stability
  on the proper Levis when defined. Use `InvariantTrace`, the invariant
  expansion in the quasi-split case with its local identifications, and
  the support conditions on the weighted rows.
* For each test use `Rows`. These are matching transfers, the Weyl ratios,
  the two orbit identifications and local comparisons of individual rows
  for (10.8)–(10.9). At missing Levis identify the invariant rows with
  the geometric values of §9 as in `GlobalLeviValue`. The pair classes
  refer to the weighted summands at the actual auxiliary settings.
* On the immediate proper auxiliary settings assume stability of the
  **orbital** residual from §7 and `StableLocal` for the weighted
  distributions. The latter includes stability and vanishing for proper
  data. These are the smaller stability and local inputs used on p. 132.
  The full residual on such a group is constructed in the recursion.

## Conclusions

There is a unique family of geometric traces satisfying `Solves`, which
prescribes the invariant form and the values on every smaller stable
quotient. Every solution satisfies `Expansions`. In particular the
smaller traces have stable full residuals, the hypotheses for the
one-step comparison hold, and (10.1)–(10.4) hold on every member of $P$.
The proper Levi factor in (10.3) is the ratio $|W_0^M|/|W_0^G|$ from the
counting on pp. 135–136, correcting the product printed on p. 131.

For a quasi-split member, `StableLocal` on that member gives (10.5) and
vanishing of the difference on stably null tests. Hence under this local
hypothesis the full residual is stable exactly when its orbital part is
stable. No stability hypothesis at a member is needed merely because it
is the starting point of the recursion.
