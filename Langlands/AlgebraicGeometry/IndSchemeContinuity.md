# Functoriality of the topology on field points

Let $K$ be a field and let $P,Q$ be sequential presentations of functors
$F,G$ on commutative $K$-algebras. Give $F(K)$ and $G(K)$ the final
topologies `P.geometricTopology` and `Q.geometricTopology` from the
Zariski topologies of the respective stages.

`Langlands.IndSchemePresentation.GeometricContinuityStatement` states that
every natural transformation $F\to G$ induces a continuous map
$F(K)\to G(K)$ and that the topologies from any two presentations of
$F$ coincide. No finite type or algebraic closedness hypothesis is needed.

This internal result allows operations given by natural transformations,
such as translation by a rational point on a group functor, to act on
connected components independently of the presentations used to construct
the topologies.
