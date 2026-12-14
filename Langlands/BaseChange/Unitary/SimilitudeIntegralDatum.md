# Integral realizations with a varying prescribed place

For a global similitude datum $D$, `SimilitudeIntegralDatum D v` records a prime below $v$ unramified in the CM and cyclic fields, avoidance of the auxiliary places, and a maximal-Witt matrix chart identifying the basis lattice with matrices integral at every CM completion over $v$.

`eventually_nonempty` constructs these data at all but finitely many places of the totally real field. It applies `IntegralBasis.eventually_integral_chart` with the given basis and the rational scalar action through the totally real field. The two unramified conditions pull back along restriction to rational places by `tendsto_under_cofinite`. In even rank the proof excludes the parity witness already furnished by $D$, along with the stabilizing and division places.

`prescribed` replaces the prescribed place by $v$ and uses the explicit chart to witness quasi-splitness. All the global algebraic inputs and the auxiliary witnesses are retained. `model` uses `EtalePlace.datum`, and `charts` identifies its three coefficient rings with the local rings of `prescribed`. The base identification is the identity. The other two invert the decomposition of a completed tensor product into fields. `IntegralBasis.conjugation_entry` and `EtalePlace.generator_tensor` give compatibility with CM conjugation and the cyclic action respectively.
