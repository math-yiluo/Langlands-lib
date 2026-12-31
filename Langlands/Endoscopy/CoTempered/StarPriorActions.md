# Scalar action from prior local relations

`StarPriorActionsStatement` isolates the part of the scalar reduction in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem 1.10.5(2), where the local relations are already available from Hypothesis 1.10.4. It is an internal consequence for a fixed assignment of packets and operators.

Assume `L.PacketInput G`. Let `x` be a key of strictly smaller degree or a tempered key for `G` itself. Require multiplicity freeness of its packet. For any presentation `p` of `x` with normalized multiplicative operators (`PacketCoordinates.Normalized`) and any counts `N` realized by these operators, the self-map for every word acts on every copy of every marked summand by the pairing at the component of that word.

The conclusion applies to the given counts. It includes the flip on a maximal stage without selecting a distinguished summand. Neither co-temperedness of `x` nor a nonempty fiber above every inducing occurrence is required.
