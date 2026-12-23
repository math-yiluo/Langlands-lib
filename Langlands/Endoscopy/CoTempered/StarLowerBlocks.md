# Simultaneous shortening in a tempered packet table

`StarLowerBlocksStatement` constructs the parameter of Theorem C.4.3
in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), used in §§7.3–7.5.
It gives the `lower` field of `StarSegmentGeometry`.

Assume the single-block sign and determinant comparison, the catalog key
and assembly statements, finite direct sums, the parity matrix comparison
and the index parameter result. Use a tensor catalog with packet coordinates,
ordinary determinant compatibility and presentations of all keys. Fix a
Weil basis embedding and table labels. There must be field coordinates at
every key, and at every tempered key the labels in those coordinates must
satisfy `TemperedBlockLabels`.

Given a tempered occurrence of good parity and a label $(ρ,d)$ present in
it with $d\geq 2$, there exists a tempered key of good parity in the same
group family. Its multiset of labels is obtained by shortening **all**
copies of $(ρ,d)$ to $(ρ,d-2)$, deleting them if $d=2$. There is no claim
here that the Jacquet module for an occurrence at the first key is nonzero.
