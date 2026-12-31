# Individual germs at a norm parameter

In *A stable trace formula III. Proof of the main theorems*, §3,
pp. 30–31 and 34–37, Arthur obtains local orbital representatives by
reducing weighted germ expansions to (3.4) and (3.7). Here a transfer
argument derives the stable representatives for `individualDifference`
from ordinary paired **comparison** expansions. The proof takes place on
compact inputs before projection to a central character.

## Parameters with and without a source class

Let $D$ be the source height data, $H$ the auxiliary height data and
$n$ a continuous map between their parameter spaces compatible with
matching. A source parameter is occupied if its semisimple fibre is
nonempty. `TransferParameters.OccupiedLimits` requires that a norm
$n(c)$ in the closure of parameters of source Levi points regular in
the ambient group be occupied. This is an explicit geometric hypothesis
for this argument. Closedness of the occupied set suffices, since the
Jordan decomposition gives an occupied parameter at every regular point.
The condition leaves room for norms with empty fibre.

`source_representative` starts with ordinary germs on occupied fibres
for a map $I$ on source distributions and a subspace $S$ of compact
ambient inputs. For $f\in S$ and an auxiliary parameter $c$ it produces
a compact source class $x$ satisfying
$$
  \gamma(x)=I(\gamma)(f)
$$
for every distribution supported at $n(c)$ and for ambient-regular
evaluations sufficiently near $n(c)$. In the occupied case this follows
from the two clauses of `Germs` since the ordinary dual is the full
dual. In the empty case the only supported distribution is zero and
`OccupiedLimits` gives a neighbourhood containing no ambient-regular
source parameters. One may take $x=0$.

## Transfer and extension

Take the norm charts of `MatchingLevi`. Every term with nonzero transfer
coefficient at a common matching point is ambient-regular on the source
side. Its parameter is the norm of the auxiliary parameter. Continuity
therefore gives one neighbourhood on which the regular germ identity
holds at **all** terms of each row. `transfer_near` sums with the
transfer coefficients by `dualMap_eval`.

In `MatchingLevi.germs_of_comparison` take $I$ to be `weightedDefect C`,
the comparison integral for `C` minus the invariant integral. With $t$
the transfer of compact classes, the representative is $-t(x)$.
Indeed `individualDifference_eq` gives
$$
  \operatorname{individualDifference}(C,i)(\delta)=-I(t^*\delta)
$$
on stable geometric arguments. At the singular fibre, finiteness of
orbits from the auxiliary Jordan data gives stable geometric membership,
and `geometricAt_map` gives support of $t^*\delta$ at the norm.
On common matching points use `transfer_near`. Density supplies
separation, so `germsOn_univ` extends regular agreement to every nearby
regular point by comparing the representatives at neighbouring fibres.

`MatchingLevi.germs_of_rows` applies this to the compact parabolic kernel.
It uses `OrdinaryGermRows` at every occupied source centre, the local
induction hypotheses, paired developments for earlier triplets and the
regular equisingular statement. `Evaluations.ordinary_germs` applies
the paired cancellation to the inclusion of this kernel. This requires
neither a fixed-character realization of the comparison difference nor
finite-dimensional auxiliary local test quotients. The identification
of this individual difference with a specified supplementary distribution
uses the separate individual equations. The full quasi-split endoscopic
integral of (3.1) includes the supplementary term.

When the auxiliary local test quotients are finite-dimensional,
`AuxiliaryHeight.expansion_iff_germsOn_univ` identifies full local
representability with reduction to the Shalika term on the common
regular set of a target Levi. The forward direction interpolates the
singular values and uses regular separation. Conversely `singular_iff`
applied to a local representative gives its values near the fibre
through the Shalika projection. Comparing with its prescribed regular
values gives the expansion. Thus the germs from the comparison rows
also give the surviving term in the form of (3.7).
