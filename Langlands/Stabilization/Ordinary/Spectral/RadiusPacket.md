# The SL₂ multiplicity calculation at one radius

The sources are Labesse–Langlands, *L-indistinguishability for SL(2)*, §5, p. 756 before (5.9), and §6, Propositions 6.7–8, pp. 774–775 and the component group formulation on pp. 778–779, together with Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1 (2), p. 1241. The radius is that of Arthur, *A stable trace formula I*, §3, (3.5), pp. 39–40.

Let `X : SL2Packet B ν c` have component group $C$, distinguished multiplicity $d_0$ and pairing $\chi_i$ given by the product of local signs. `packetAverage` extends the function

$$
i\longmapsto\frac{d_0}{|C|}\sum_{x\in C}\chi_i(x)
$$

by zero outside `X.members`. The packet data of `Spectral.Examples.SL2Packet` include split $SL_2$, trivial twisting and character, the common pair $(\nu,c^V)$, component orders $1,2,4$, the torus coordinates, signed transfer rows with their counts, constancy of the principal contribution and vanishing of unrelated rows. These data and the specialization `SL2PacketStatement` are explicit inputs. The latter is the packet calculation with a full pair identity as hypothesis.

`Identity.packet` requires the radius identity for the original family $d$ only at $t=r(\nu)$. Assume the transfer inputs `B.Inputs N`, semi-finiteness of $d$, separating peaks, an admissible level, and one member with trivial pairing and coefficient $d_0$. The auxiliary family `B.coefficients` satisfies the full pair identity by `adelicDiscreteDecomposition`. By `Identity.at_pair`, the projection of this auxiliary family at the packet pair agrees with that of $d$. The two label indicators act as the identity at every member, including the distinguished one. Applying `SL2PacketStatement` to the auxiliary family and substituting the equality at this pair gives the following results.

* Every displayed datum other than the principal one has weight $1/4$.
* The principal contribution is $d_0/|C|$ at every member.
* The original coefficient equals `packetAverage`, hence equals $d_0$ when the pairing is trivial and zero otherwise.

`Identity.multiplicity` deduces this last dichotomy in $\mathbb N$ when the discrete coefficients count occurrences on the packet. Identifying those coefficients with actual spectral multiplicities, constructing packet data and fixing the distinguished normalization remain separate inputs.

`packet_trace` passes the coefficient formula to tests. The nonzero terms on a fixed test lie among the finitely many constituents at $\nu$ visible on its compact types. Since the packet has one infinitesimal character, the averaged sum converges to the adelic trace of the packet restriction, without a finiteness assumption on the whole packet.
