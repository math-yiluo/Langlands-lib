# From the lifted trace identity to global correspondence

`Langlands.KazhdanPatterson.kpCuspidalGlobalCorrespondence_of_inputs`
proves `KPCuspidalGlobalCorrespondenceReductionStatement`. It assumes the
local existence and global trace statements in that implication.
It applies `kpCuspidalGlobalCorrespondence_of_restricted_local`, which
only requires local existence under Mezo's Assumption 1 for cuspidal
realizations trivial on the split centre. The unrestricted local premise
implies this restricted one by ignoring those two hypotheses.

## Topologies and local lifts

At each finite place, `twistedSplit` transports the splitting data from
`exists_kpFinitePlaceLocalSplitData_isHomeomorph` to the twisted presentation
of the cover. The map between the presentations preserves the group
coordinate. Pulling back the topology by this map therefore preserves the
local homeomorphism property of the projection. The proof uses
`LocalSplitData.exists_topology_eq` to realize that topology by splitting
data and composes the two homeomorphisms.

Fix a finite set `V` containing the exceptional set in the trace statement.
For each place in `V` apply the restricted local premise using the
transported data and the two hypotheses from the global statement. The character relation supplies irreducibility and
admissibility. Apply `KPCuspidalLiftedTraceIdentityStatement` with these
lifts and Haar measures on the local covers.

## From the spectral family to a single subspace

`Langlands.Character.productTraceMultiplicityOne` shows that the resulting
family has a unique index and that each component at a place in `V` is
equivalent to the corresponding local lift. `isotypic_equiv` transports the
isotypic condition along this equivalence. Precomposing each intertwining
map with the inverse equivalence preserves nonvanishing and gives a range
containing the old range. The closed span condition follows by monotonicity.
Thus the unique subspace lifts at every place in `V` and already lifts at
all other finite places by the trace statement.

Every discrete subspace lifting outside `V` lies in the closed span of the
same family, hence in its unique member since that member is closed. It
is nonzero, invariant and closed. Irreducibility gives equality
(`eq_of_single_span`).

Finally `unique_of_large_sets` takes the subspace obtained for the original
exceptional set. For any competitor lifting at almost all finite places,
enlarge the exceptional set by the finitely many failures. Both subspaces
then equal the unique member for the enlarged set. The identity isometry
on the common subspace gives the required unitary equivalence.
