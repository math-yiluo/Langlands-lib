# Fixed-level trace class for the ordinary rank-two quotient

`KPRankTwoFixedLevelTraceClassStatement` asks for the following special case of discrete smoothing. For any number field $K$, use the full discrete spectrum $D$ of the canonical quotient for $\mathrm{GL}_2$ modulo the split centre. For every Borel measurable structure at infinity with Haar measure $\nu$, every smooth compactly supported kernel $\psi$ there, and every compact open subgroup $U$ of the finite adelic group, the compression to $D$ of

$$ A_\nu(\psi)L_U $$

should be trace class. Here $A_\nu$ integrates the ambient action and $L_U$ is the orthogonal projection to the $U$-fixed subspace. This internal statement isolates the smoothing input for ordinary tests. The results below are conditional on it.

## Reduction for finite tests

Write $Q$ for the spherical projection at infinity and outside $V$, $T$ for a finite test product on $V$, and $P$ for the orthogonal projection to $D$. Invariance of the discrete spectrum under the unitary action implies that $P$ commutes with translations, hence with $T$. In particular $P$ preserves the simultaneous spherical space. Since $P$ is self-adjoint, it commutes with $Q$ as well.

Take $\psi$ to be the correlation of the input kernel $\varphi$. By `KPLinearAmbientLevel`, the ambient test equals $Q A_\nu(\psi) TQ$, and there is a compact open $U$ with $L_U TQ=TQ$. Writing $C$ for compression to $D$, the above commutations give

$$ C(Q A_\nu(\psi)TQ) = C(Q) C(A_\nu(\psi)L_U) C(TQ). $$

The middle factor is trace class by hypothesis. The ideal property gives `kpAmbientTest_discrete_traceClass`.

## Ordinary trace family

Assume compactness of the additive adele quotient and fix a cuspidal realization trivial on the split centre. Use continuous identifications of the two finite completion models with continuous inverses. For any $V$ and any Haar measures at the places of $V$, `kpAmbientTest_ordinaryTrace` obtains `IsRankTwoOrdinaryTrace` for the discrete traces of the outside word operators times the ambient tests, provided some test gives nonzero trace on the distinguished compression. The image condition and the compression formula come from `KPLinearAmbientTest`. The common operator on the closure is `kpLinearArchSquare`, which commutes with the translations at $V$.

If the spherical projection on that closure is nonzero, `exists_kpAmbientTest_ordinaryTrace` chooses a kernel $\varphi$ by the trace detection theorem of `KPLinearAmbientTest`. It works for the whole family of finite tests and outside words with those measures.
