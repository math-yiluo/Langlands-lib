# The ordinary Hecke setup of a signed assembly

The ordinary discrete trace in Arthur §7.4, (7.4.7)–(7.4.8), and Mok §8.4,
(8.4.1)–(8.4.3), is evaluated with specified local tests. This internal
construction keeps the global spectral data fixed when varying these tests.

Fix finite arithmetic data `P`, rows `R`, an assembly `A` of the resulting
signed places and a `Late.OrdinaryOrigin` over the prescribed fields at the
standard degree. `FiniteData.Chart` supplies the cuspidal embedding, the
identifications of the local points with the specified open subgroups,
second countability of the local groups and right invariance of their Haar
measures.

`Chart.Split` records a choice of adelic coordinates and a Haar measure on
the subgroup complementary to the distinguished and auxiliary places. The
first projections are the given local maps, the last projection drops the
selected factors and sends each insertion there to the identity. The record
also specifies which additional finite sets are disjoint from those places.
Its admissibility field concerns all functions satisfying `ComplementaryTest`.

`Chart.Split.setup` uses this splitting, a complementary test space meeting
that condition and any initial root to construct `HeckeSetup`. Its spectral
data come from the given model. In particular the stable forms are the
principal system's forms, the discrete spectrum uses the model's levels,
and the proper sources are evaluated at the parameter of the embedded
blocks. The root serves only to specify the initial tensor test.

`OutsideSetupStatement` deduces the existence of such a splitting and
admissibility of the resulting setup from the model, base, splitting and
admissibility statements. The complementary space and root are quantified
after the splitting. Nonvanishing of a square and matching of stable terms
are separate assertions.
