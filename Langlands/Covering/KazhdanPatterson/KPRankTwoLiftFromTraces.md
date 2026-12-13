# A rank-two global lift from a finite product trace identity

`kpRankTwoLiftFromTraces` proves `KPRankTwoLiftFromTracesStatement`.
It deduces [existence at all finite places](KPRankTwoGlobalLiftExistenceStatement.md)
from three hypotheses.

* [Product trace multiplicity one](../../Representation/Character/ProductTraceMultiplicityOneStatement.md)
  for small types separates families of irreducible admissible representations.
* `KPRankTwoMeticLocalLiftInput` specializes
  [metic component lifting](KPMeticLocalComponentLiftStatement.md) to rank two
  and twist zero. For each metic component and each allowed choice of local
  splitting data, it supplies a linear component and a character lift of it.
* The [rank-two trace identity](KPRankTwoLiftedTraceIdentityStatement.md)
  supplies a finite set of places and a discrete spectral expansion for
  the product of the supplied local characters there.

The implication is internal to these formulations. The three inputs remain
hypotheses throughout.

## Proof

Take the finite exceptional set $V$ from the trace identity. At each place in
$V$, `exists_kpTwistedFactorSplit` supplies local splitting data inducing the
required topology. It starts with the splitting data from
[`exists_kpFinitePlaceLocalSplitData_isHomeomorph`](KPLocalSplitDataOfTopology.md)
and transports them along the equivalence to the twisted model. The equivalence
preserves the projection because the cochain changes only the central coordinate.
The composite homeomorphism therefore identifies the resulting topology with
that of the adelic factor.

Choose a linear component and a character lift for each of these splittings
using the local hypothesis. Equip the covering groups with their Borel
structures and Haar measures. The character lift supplies admissibility and
irreducibility. Apply the trace identity with these choices, then apply product
trace multiplicity one to its convergent sum. This yields one index $i$ whose
local representations are equivalent to the chosen lifts simultaneously at all
places in $V$. Only existence of the index is used, including when $V$ is empty.

Keep the genuine discrete subspace $X_i$ from this term. The trace hypothesis
already gives the lift property outside $V$. Inside $V$,
`IsKPL2RightTranslationIsotypic.of_equiv` transports the isotypicity of $X_i$
to each chosen lift. Precomposing an intertwiner with the inverse equivalence
preserves its range by surjectivity. In particular a nonzero intertwiner stays
nonzero, and the closed span of the new ranges contains the old closed span.
This gives the required witnesses at every finite place for the same $X_i$.
