# Matching a genuine factor with a covered segment

`KPMeticSegmentMatch` relates a genuine representation $P$ of rank $r$, an ordinary segment $\Delta$ and a covered cuspidal segment $A$. The latter has degree $r$ and starts at zero. The same $P$ must be a head of $A$ for some central character. Heterogeneous equality records the change of rank index. There must also be an ordinary segment $\delta$ whose expansion by the length of $A$ is $\Delta$. At each integer $k$ the weak class of $A$ at $k$ must have the head of the twist of $\delta$ by $k$ times its length in the sense of `KPWeakClassHasHead`.

This packages the head hypothesis used for covered products together with the comparison data of `isLinked_expand_of_weaklyLinked`. It includes no assumption about linkage with a second segment.

`KPMeticSegmentMatch.of_cosocle` constructs this relation given the expansion and weak classes, the rank and starting point, and the following local data.

* A linear action is equivalent to the reindexed ordinary head model under consideration. `meticScalar_of_reindexed_equiv` separately transports scalar characters along such an equivalence.
* A compatible genuine central character of $P$ gives uniqueness up to isomorphism for genuine essentially square-integrable factors lifting to the linear action with that character, as in `KPMeticFactor.compatible`.
* For each compatible character, a head of $A$ exists and every such head lifts to the reindexed model, as in the cosocle clause of `KPSegmentHeadCorrespondenceStatement`. Heads of $A$ are assumed to satisfy `KPMeticFactor`.

Choose the character given by uniqueness and a head for that character. The head has the prescribed central character by `IsKPSegmentHead.hasCentralCharacter`. Transporting the linear lift along the equivalence lets uniqueness identify the head with $P$. The inverse isomorphism transports the irreducible head property while preserving the inducing representation. This argument works for a general cocycle family with the stated hypotheses.
