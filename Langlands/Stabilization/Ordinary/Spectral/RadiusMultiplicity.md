# What one radius determines in a split SL₂ packet

The reference is Labesse–Langlands, *L-indistinguishability for SL(2)*, §5, p. 756 immediately before (5.9), §6, Propositions 6.7 and 6.8, pp. 774–775 and the component group formula on pp. 778–779. The spectral comparison uses the size of Arthur, *A stable trace formula I*, §3, pp. 39–40 following (3.5), and a single pair in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1 (2), p. 1241.

## The packet calculation

Use the ordinary `SL2Packet` data at $(\nu,c^V)$, with trivial twist and character. Write $C$ for the component group, $d_0$ for `X.d`, and $\chi_i$ for the product of the local signs at member $i$. `packetMultiplicity` is the natural number $d_0$ for a member with $\chi_i=1$ and zero otherwise, extended by zero outside the packet. Write it as $n_i$. Write $p_i$ for the unweighted principal transfer at this pair.

`packet_torus` transports the two kernel orders, determinant, automorphism component order and centre factor to the quadratic coordinates of `sl2Coefficient`. In the MW normalization this gives $1\cdot(1/2)\cdot 1\cdot(1/2)=1/4$. The principal weight is one. The signed rows have finite support in the product of the two source label spaces, so the iterated transfer sum equals a finite sum. On the nonidentity component $x$ this gives $2d_0\chi_i(x)$ for $|C|=2$ and $d_0\chi_i(x)$ for $|C|=4$, using the unsigned counts in `SL2Packet.rows`. The case $|C|=1$ has no such component. In all cases the weighted proper terms are $d_0\chi_i(x)/|C|$. The remaining sources have zero rows here.

`pair_deviation` thus rewrites the pair coefficient as

$$
p_i-\frac{d_0}{|C|}+\frac{d_0}{|C|}\sum_{x\in C}\chi_i(x).
$$

`average_eq_count` identifies the last term with $n_i$. Translation by a component where the character differs from one forces a nontrivial character sum to vanish. The trivial character contributes $|C|$.

## Relative and absolute counts

Let $a_i$ be the original discrete coefficients. Assume semi-finiteness, `B.Inputs N`, a level containing the ramified places, and `Identity` at $t=|\operatorname{Im}\nu|_N$ only. For example, `OrdinaryCover.identity` supplies this equality under its ordinary comparison hypotheses. `identity_iff_pairs` and the two labels of each member give

$$
a_i-n_i=p_i-d_0/|C|.
$$

By constancy of the principal transfer on the packet, `Identity.relative` proves that the left hand side is independent of $i$. When $a_i$ counts occurrences and some member has nontrivial pairing, `Identity.excess` gives a unique common excess in $\mathbb N$, namely the count at any such member. For a nonempty packet `Identity.ordinary_counts` proves that agreement at one member is equivalent to the multiplicity formula throughout the packet. A trivial-pairing member of multiplicity $d_0$ supplies the usual normalization. An absent nontrivial-pairing member also suffices. In either case `Identity.normalized` computes the principal term and obtains the packet trace from `packet_trace`, with finite support on each test.

The proof uses no assertion of `SL2PacketStatement` and no assumption of separating multipliers. It still requires the packet geometry, row counts, stability of the principal transfer, the comparison with ordinary occurrences and, for absolute multiplicities, one verified normalization. It does not establish those automorphic inputs or classify all packets.
