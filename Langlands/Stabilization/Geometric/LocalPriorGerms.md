# Comparison and stability of lower germs

Arthur, *A stable trace formula III. Proof of the main theorems*, §3, uses
comparisons of weighted integrals on smaller groups to identify lower germs
in (3.3), and stability on smaller groups in the stable reduction. This
module gives an induction for that implication with the triplets, domains
and developments of `Local.Weighted.GermConsequences`. It uses the proved
`germConsequencesLaws`, which performs the comparison at a single triplet
from the corresponding integral results and lower germs.

`OnPriorTriplets A k d` ranges over all triplets strictly earlier than the
kind `k` and dimension `d`, all the local fields of the model and all Levi
spaces. It is the first part of `LocalInductionHypotheses A t L` when
`k = t.kind` and `d = t.dimSC`. `TripletPrior` allows the same kind in
smaller dimension and also the quasi-split inner kind in at most the given
dimension when the given kind is different. This relation is transitive by
cases. `onPriorTriplets_induction` uses strong induction on `tripletRank` to
prove an assertion throughout this strict lower set. Transitivity keeps
all recursive steps inside the allowed set. In particular an integral
result throughout that set gives both parts of the integral induction
hypothesis at each of its members, since all larger Levi spaces in the
member are covered as well.

For `prior_germs_of_comparison`, `PairedDevelopments P Q` requires that
each selected pair of germs at compatible centres have paired expansions
with integral rows selected by `P` and lower pairs selected by `Q`.
`prior_stable_germs_of_stability` uses the analogous `StableDevelopments`
with the stable equisingular domain and the compatible systems of
`StableGermTerm`. These are closure hypotheses on the expansions. The
conclusions are respectively `EndoscopicGermIdentity` and `StableGermValues`
for the selected germs at every earlier triplet.

At an induction step for `s`, `priorPairs` or `priorStable` restricts the
selection of lower terms to triplets strictly earlier than `s`. All middle
terms retain their original integrals, arguments and germ representatives,
since each already comes with the required strict inequality. This matters
because `germConsequencesLaws` takes a full local induction hypothesis for
germs. For the restricted selection its first clause follows by induction,
and the clause about larger Levi spaces in `s` is vacuous by strict decrease
of `tripletRank`. Apply the law using the integral comparison or stability
at `s` itself, available since `s` is strictly below the original bound.
Neither result establishes an ambient germ identity at that bound.
