# Compact subgroup volumes for compatible Haar measures

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), p. 25, transports centralizer measures by an isogeny. Proposition 8.2.5, p. 144, expresses a local count as an orbital integral multiplied by the volume of an integral subgroup under the hypotheses there, including connected special fibre. This module states an index calculation for comparing such factors. See also Halleck-Dubé, [*The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Remark 17.7, p. 173, on compatibility on small compact opens.

## Kernel and image

For a group homomorphism $f:G\to H$ and subgroups $L\le U$ with $f$ injective on $L$, `KernelIndexStatement` gives
$$
 [U:L]=|U\cap\ker f|\,[f(U):f(L)].
$$
Indeed, insert $U\cap f^{-1}(f(L))=L(U\cap\ker f)$ in the tower. The cosets of $L$ there correspond to elements of $U\cap\ker f$ since the intersection with $L$ is trivial. Natural number indices and cardinalities take the value zero for infinite sets of cosets or elements.

## Arbitrary compact opens

Let $G,H$ be Hausdorff topological groups with Borel Haar measures $\mu,\nu$. Suppose $f$ is continuous and restricts on some compact open subgroup to an isomorphism onto an open subgroup. For any compact open subgroups $U\le G$ and $V\le H$, put $I=f(U)$ and $C=I\cap V$. Define
$$
 a=[V:C],\qquad b=|U\cap\ker f|\,[I:C].
$$
`HaarIndexStatement` asserts that $a,b$ are positive and that [compatibility](HaarTransport.md) is equivalent to
$$
 a\mu(U)=b\nu(V).
$$
To see the direction of the indices, intersect a subgroup on which $f$ is an isomorphism with $U$, obtaining $L$. Its image remains compact open. Then $I$ is compact open too. Apply the [compact open subgroup volume formula](../../Analysis/Local/CompactOpenIndexHaarProof.md) to $L\le U$, $f(L)\le I$, $C\le I$ and $C\le V$. The kernel formula gives the missing factor in $[U:L]$. All the indices are finite and the displayed equation reduces to $\mu(L)=\nu(f(L))$. For the forward implication one can start with a subgroup witnessing compatibility and restrict its mass equality to $L$ by the same index formula.

For example, if $f(U)\subseteq V$, equal volumes hold for a compatible pair precisely when $[V:f(U)]=|U\cap\ker f|$.

## Local counts

With compatible measures, `HaarCountStatement` takes complex numbers $M=\mu(U)x$ and $N=\nu(V)y$ and gives
$$
 aM=bN \quad\Longleftrightarrow\quad x=y.
$$
The common volume factor is positive and finite. The statement isolates the cancellation needed when $M,N$ are local counts and $x,y$ are stable orbital integrals. The count identities and the comparison of the two counts are separate geometric inputs.
