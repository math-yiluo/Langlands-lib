# The ordinary spectral model for the late comparison

`OutsideModelStatement` is an internal step in the use of the ordinary discrete
trace in Arthur, §7.4, (7.4.7)–(7.4.8), and Mok, §8.4, (8.4.1)–(8.4.3).
It collects the spectral facts that can be obtained before a signed assembly
of local tests is chosen.

`Late.OrdinaryOrigin F E N` fixes a quasisplit principal site of a Hecke
diagram over the number field $F$, the inputs to connected stabilization,
and an ordinary model that reads the invariant distribution there. It includes
a degree $N$ general linear parameter map for $E/F$ and a transfer of unramified
classes. Its arithmetic hypotheses include rigidity for fitted sums,
Frobenius cycles away from finitely many places, the behavior of imaginary
coordinates under duality, and block descriptions for selected proper
inducing terms. The rank hypothesis `below` requires support and exhaustion
only in degrees strictly less than $N$.

`OrdinaryOrigin.Ready` combines separation, injectivity of the class map,
connected stabilization at this site, and existence of the counted discrete
spectrum. For every permitted finite set and every linear parameter it also
asserts the comparison at the parameter radius and the source description
of the proper terms at the corresponding class. Construction of the site,
the arithmetic inputs and the matching of packet tests are separate problems.
