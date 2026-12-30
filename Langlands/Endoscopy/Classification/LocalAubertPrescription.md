# Ordered factors of a prescribed co-tempered split

This application makes the two factors of the second character identity
explicit. It uses the twists of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin](https://arxiv.org/abs/2410.13504v3),
§1.6 and Remark 1.6.1, pp. 21–22, and the ordered product calculation in
Theorem 5.4.1, pp. 102–103.

## Reading a particular split

`LocalSystem.prescribed_split` takes a split at a representative $s$, two
keys $y,z$ realizing the prescribed groups and twisted multisets, and an
embedding induced by the two characters. It uses `Orbital.prescribe` of
[PacketMatching](PacketMatching.md) so the occurrence types of the two
given parameters can differ from the ones in the table. The positive
key is $y$, the negative key is $z$ and both twisting characters are
unchanged. By [LocalFactors](LocalFactors.md) the standard degrees sum
to the ambient degree and both are strictly smaller when the class of
$s$ is nonzero.

`ordered_packets` uses [LocalAubertTwists](LocalAubertTwists.md) with its
full hypotheses, including coverage by one atlas and the coherent choices
with their changed tempered inputs. The charts give both normalized
character identities on the extended table. Common twists in the block
models imply closure for the selected pair by `BlockModels.closed`.
The conclusion uses the very same installed Aubert family on both sides.
Existence of keys for arbitrary external multisets and realization of the
geometric inputs are separate hypotheses.

## Packet signs and virtual sums

For each side $p$ with untwisted multiset $M$, `SidePacket` records
the prescribed occurrence bijection and pairing, multiplicity freedom,
and the identity
\[
  D_{p}(0,t)=\beta(M)\,S_{p}(0,t).
\]
Here $D_p$ is the point distribution of the actual packet, transported
to the factor parameter. The virtual sum $S_p$ uses the old tempered
pairing and the subgroup index of that factor. The proof takes the
assignment, sign and virtual formulas at the ambient and side keys.
Multiplicity freedom comes from the exchanged tempered packet.
`sideIdentity` of [AubertAtKey](AubertAtKey.md) evaluates the sign before
twisting, and `localIndex` and `pointSideSum_eq` multiply the two row
values by the same correction, also at split $\mathrm O(0)$.

For a supported $f$ and a normalized matching pair $(t_+,t_-)$,
`OrderedPackets` includes the virtual identity
\[
  S_x(s,f)=S_{p_+}(0,t_+)\,S_{p_-}(0,t_-).
\]
Indeed, `Charts.OrderedIdentity` identifies the product of point
distributions with the ambient point distribution. The assignment
and `correction_mul` express the latter as the product of the two
untwisted signs times $S_x(s,f)$ after the same index conversion.
Cancelling the nonzero signs proves the equality.
