# Vanishing for limits of nonrelevant compound terms

Arthur, *A stable trace formula I*, §6, pp. 87–89, Propositions 6.2
and 6.4, requires spectral vanishing before extending (6.6) to all
the indicated data. This module proves a sufficient criterion for
the proper extension sum `LeviExtensionSum.B`, using the two cases
of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.7, pp. 1198–1199. The vectors of upper
translates use `NonrelevantTensor` from the treatment of X.4.9,
pp. 1202–1203.

## The limiting data

Fix a star Levi, datum and spectral index. `TensorLimit` embeds an
index set \(J\) into the finite set of extensions. Off its image
the weighted target values must vanish. Along a nontrivial filter
assume the entries of a vector \(v(z)\) tend to the respective
**unweighted** target values. Eventually \(v(z)\) must belong to
the complex span of nonrelevant tensors for the weights
\(w_j\) pulled back from `extensionWeight`. This allows different
decompositions along the filter and includes constant families.

For a tensor from `atPlace`, the factorization and compatibility of
the constant terms and the nonrelevant local induction at one
place allow the first part of `placeVanishing` to be applied.
For an `auxiliary` tensor, its fixed lifts, integrable terms and
almost everywhere realizations by regular expansions give the
second part. This step uses `Descent.AuxiliaryDescentStatement`
as an explicit hypothesis from the auxiliary descent theory,
in particular the regular expansion in vol. 2, VI.6, pp. 719–720.
In both cases the injection into the semi-global indices respects
the weights and omits only zero weighted terms.

The linear functional \(v\mapsto\sum_j w_jv_j\) therefore kills
the indicated span. `eventually_zero` applies this kernel inclusion
to the family. `weighted_limit` uses the entrywise limits and
finite reindexing to identify the limit as `B`. Uniqueness of
limits gives `zero`. For a nonquasisplit source `endoscopic_zero`
also gives zero for the corresponding `StarLevis.correspondence.I`,
which is the proper sum in that case.

The criterion does not establish that every nonrelevant datum or
representation admits such a decomposition. It makes no inference
from a missing global Levi alone and does not replace the global
vanishing input for noncorresponding Levis.
