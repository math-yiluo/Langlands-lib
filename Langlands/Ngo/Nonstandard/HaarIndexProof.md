# Compact open volumes and the matching criterion for Haar measures

`Langlands.Ngo.Nonstandard.haarIndex` proves
[`HaarIndexStatement`](HaarIndex.md). Let $G,H$ be Hausdorff topological
groups with Borel Haar measures $\mu,\nu$. The continuous homomorphism
$f:G\to H$ is injective on some compact open subgroup with open image.
Choose arbitrary compact open subgroups $U\le G$ and $V\le H$. Write
$I=f(U)$ and $k=|U\cap\ker f|$.

## Restricting to a subgroup where the map is injective

Suppose first that $L\le U$ is compact open, $f$ is injective on $L$ and
$J=f(L)$ is open. Then $I$ is open because it contains $J$, and compact
by continuity. By [`kernelIndex`](KernelIndexProof.md),
$$
  [U:L]=k[I:J].
$$
An open subgroup has finite index in a compact group by
[`Langlands.Haar.finiteIndex_subgroupOf_compact_open`](../../Analysis/Local/CompactOpenIndexHaarProof.md).
Thus $[U:L]>0$ in the natural number convention, and the identity gives
$k>0$. In particular the kernel inside $U$ is finite.

The proof of `compare_subgroup` applies `Langlands.Haar.relIndex_mul_measure`
to the two inclusions to get
$$
  \mu(U)=[U:L]\mu(L),\qquad \nu(I)=[I:J]\nu(J).
$$
Hence $\mu(U)=k\nu(I)$ is equivalent to $\mu(L)=\nu(J)$ by cancellation
of the positive finite factor $[U:L]$ in the extended nonnegative reals.

Now take any compact open $A$ on which $f$ is injective with open image,
and let $L=A\cap U$. This open subgroup is closed in the compact group $A$,
so it is compact. Its image is open by
[`IsCompactOpenIso.isOpen_image`](HaarTransportProof.md). Apply the preceding
comparison to $L\le U$ and $L\le A$. The kernel factor for $A$ is one by
`kernelIndex` with both subgroups equal to $A$. We obtain
$$
  \mu(U)=k\nu(I)\quad\Longleftrightarrow\quad
  \mu(L)=\nu(f(L))\quad\Longleftrightarrow\quad \mu(A)=\nu(f(A)).
$$
If the measures [match](HaarTransport.md), take $A$ witnessing the match.
Conversely, if $\mu(U)=k\nu(I)$, the subgroup supplied by the local
isomorphism hypothesis witnesses the match. This argument needs no second
countability assumption.

## Allowing an arbitrary target subgroup

Put $C=I\cap V$, $a=[V:C]$ and $d=[I:C]$. Both indices are positive by
compactness of $I,V$ and openness of $C$. The same volume formula gives
$\nu(I)=d\nu(C)$ and $\nu(V)=a\nu(C)$, so $a\nu(I)=d\nu(V)$. Multiplying
$\mu(U)=k\nu(I)$ by $a$, and cancelling $a$ in the reverse direction,
gives the criterion
$$
  \operatorname{MatchesHaar}(f,\mu,\nu)
  \quad\Longleftrightarrow\quad a\mu(U)=b\nu(V),\qquad b=kd>0.
$$
In Lean the indices $a,d$ are `I.relIndex V.toSubgroup` and
`V.toSubgroup.relIndex I`, respectively. They compare each subgroup with
its intersection with the other, so neither inclusion between $I$ and $V$
is required.
