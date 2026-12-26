# The ambient comparison and its two scalar inputs in case (c)

`Langlands.Endoscopy.CoTempered.MixedAllBranch` states
`MixedAllBranch.AllBranchStatement` with universes `u g r i o w t v k a l uc ul n`.
The result is conditional on local factor data and the four statements in
`MixedAllBranch.Lemmas`.

## Mathematical origin

In Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6(c),
the comparison of the auxiliary parameters uses the sign formula of Corollary
4.5.3. The two positive families entering the calculation are the hatted family
and the family left after removing the distinguished copy of the GL block.
The comparison of packets uses both factors at every component, as in the proof
of Lemma 4.4.4. This module specifies how the signs for those two positive
families can be retained in a single such comparison.

## Inputs

Take the star case `c`, chain `C`, label map `dual` fixing `C.ρ` and `c.X.block`,
expansion `E`, keys `y` and `x`, presentation `p` of `x`, duality `Jd` and additive
identification `move` of labels from `y` to `x`. Write
`s₁ = move.symm (p.component p.flipAll)`. `MixedAllBranch.Inputs E Jd move`
contains the following data and hypotheses.

- The ambient character and component conditions `MixedAllFactors.Conditions`
  hold for transfers `J`. The local data specify a continuous involution trivial
  exactly in the split case, an invariant additive character, full correspondence,
  and common parity for the old blocks and the GL block.
- `Y` is a `MixedSplit.Family` for `E.A` and the swapped GL block satisfying
  `MixedMarkedSplit.Hatted`. At `0` assume `MixedAmbientFamily.PositiveRows` for
  `Y.X`. At `s₁` assume it for `fun j : Fin Y.m => Y.X j.castSucc`. Both retain
  the mixed member. At these two positive factors assume ECR1 at source and target,
  existence of principal matching tests at the source and
  `MixedFactorSign.Nonvanishing` at the target.
- The two negative keys at `0` and `move 0` have equal group indices. On the
  source negative group at `0`, `Jd.dual` is the identity and `Jd.sign` equals
  one. The negative multiset of `x` at `p.component p.flipAll` consists of a
  single block. At this pair of labels take a co-tempered comparison
  `J.Negative` with infinitesimal data `R₀`. An equivalence from `R₀.Class` to
  the Weil irreducible basis intertwines duality and identifies the classes of
  the single block with the infinitesimal classes of the GL block.
- At every other `s` there exists a scalar satisfying `MixedAllFactors.Input`
  on the positive side, and one satisfying `MixedAllFactors.NegativeInput` on
  the negative side. Either side may use the principal comparison for a mixed
  key or the identity comparison in degree zero. The singleton is the only
  label at which the hypotheses prescribe a co-tempered negative row.

`Lemmas` consists of `MixedAllFactorsStatement`, `MixedComparisonStatement`,
`MixedFactorComparisonStatement` and `TransportMatchingStatement`.

## Result

There exists `T : MixedPairing.Comparison J y x` with `T.move = move`, duality
agreeing pointwise with `Jd.dual` up to heterogeneous equality, and sign function
`Jd.sign` at the source. For this same `T` and every expansion `E′` of the same chain,
including expansions on different models, there exists `MixedBranch.Factors E′ T`.
In particular the two negative signs are one and the singleton `MixedCross.sign`,
and the two positive factor inputs are available for every hatted family. This
result leaves the local hypotheses and the remaining steps of the induction
separate.

The auxiliary lemma `chooseScalars` uses choice to prescribe values at two
distinct labels while satisfying a label-dependent predicate everywhere. The
lemma `Inputs.exists_factors_and` applies `AllBranchStatement` and keeps an
additional property `Q T` for `E` whenever it follows from agreement of the component
map and duality. Both auxiliary lemmas are proved here.
