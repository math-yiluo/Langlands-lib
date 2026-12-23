# Full powers on a single tempered packet

`StarPacketPowerStatement` is an internal derivation of the divisibility
needed for a table realization of the top derivative in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Definition C.2.1 and Theorem C.4.3.

Let a table shortening be given and let $n$ be the selected block's full
multiplicity. Assume injectivity of the occurrence code and that the
operators count actual Jacquet multiplicities. Every chain of $n$ selected
Levi steps must end at the shortened group. Require injectivity of the
source pairing, bijectivity of the target pairing, linear independence of
target characters, the determinant comparison for an even orthogonal target
and the character identity on the specified component tests for the divided
power.

Then each entry of the undivided power on **every source packet member** is
divisible by $n!$, and the original Jacquet spectrum admits a `Top` for the
selected occurrence and block. There is no assertion of divisibility at
irreducible classes outside this source packet. The supported identity is
an input to the implication.
