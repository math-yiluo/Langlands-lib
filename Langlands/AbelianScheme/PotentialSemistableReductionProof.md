# Potential semistable reduction of abelian varieties

Module `Langlands.AbelianScheme.PotentialSemistableReductionProof`. The
theorem `Langlands.AbelianScheme.potentialSemistableReduction` proves
`Langlands.AbelianScheme.PotentialSemistableReductionStatement` in every
universe `u`: for an abelian variety `B` over the fraction field `K` of a
discrete valuation ring `V`, there are a local extension `V → W` of
discrete valuation rings whose fraction field `L` is a finite extension of
`K`, compatible with `K → L`, and a Néron model over `W` of the base change
of `B` to `L`, with its generic identification, whose geometric special
fibre has semiabelian identity component
(`NeronModel.HasGeometricSemiabelianReduction`). The exact quantifiers are
those of `Langlands/AbelianScheme/PotentialSemistableReductionStatement.lean`.

## Implemented proof

The proof is one application of `potentialSemistableReductionFromRaynaud`
(`Langlands/AbelianScheme/PotentialSemistableReductionFromRaynaud.lean`),
which proves the implication

```text
NeronModelExistenceStatement.{u} →
  RaynaudSemiabelianCriterionStatement.{u} →
    PotentialSemistableReductionStatement.{u}
```

to two theorems, in this order:

- `neronModelExistence`
  (`Langlands/AbelianScheme/NeronModelExistence.lean`): every abelian
  variety over the fraction field of a discrete valuation ring has a Néron
  model with its generic identification;
- `raynaudSemiabelianCriterion`
  ([RaynaudSemiabelianCriterionProof.md](RaynaudSemiabelianCriterionProof.md)):
  rational `n`-torsion for a unit `n ≥ 3` gives semiabelian reduction.

The reduction chooses `n ∈ {3, 4}` invertible in `V`, passes to a finite
extension `L` of `K` over which the `n`-torsion of `B` is rational, takes a
discrete valuation ring `W` of `L` dominating `V`, and applies Néron
existence and then Raynaud's criterion over `W`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`), §7.4, Theorem 1 (printed pp. 181–182): an abelian variety over the
fraction field of a discrete valuation ring acquires semi-abelian reduction
after a finite extension; the statement is its form for one local extension
and the geometric special fibre, as explained in
`Langlands/AbelianScheme/PotentialSemistableReductionStatement.md`. The
existence of Néron models is §1.3, Corollary 2 (printed p. 16).

After making the `n`-torsion rational over a finite extension, the
reduction applies the `n ≥ 3` case of Raynaud's criterion as stated by
Silverberg and Zarhin, *Semistable reduction and torsion subgroups of
abelian varieties*, Ann. Inst. Fourier 45 (1995), registered as
`silverberg-zarhin-1995-semistable-reduction-torsion`, §3, Theorem 3.5
(printed p. 406), with the trivial unramified extension; they refer to
SGA 7 I, Exposé IX, Proposition 4.7 for its proof. The same section states
Grothendieck's semistable reduction theorem separately as Theorem 3.4
(printed pp. 405–406), with a reference to SGA 7 I, Exposé IX,
Proposition 3.6 for its proof.
