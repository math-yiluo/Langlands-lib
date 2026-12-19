# The extra unit of codimension for positive defect

`Langlands.Ngo.DeltaCodimension.positiveDefect` deduces
[`PositiveDefectStatement`](RootCodimension.md) from the codimension
formula proved by [`rootCodimension`](RootCodimensionProof.md).
This is the local inequality of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.7, pp. 102–103,
Proposition 5.7.1 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

Write $\ell$ for the order of $w$ and $c$ for the conductor of its action
on the split Cartan $V$. The orders $m_i$ use the ramified parameter,
so the hypothesis gives $\sum_i m_i=\ell(2\delta+c)$. Thus the numerator
in `stratumIndex` is $2\ell(\delta+c)$. Since $\ell>0$, division in the
natural numbers gives $e=\delta+c$ exactly.

Apply [`boundedLabels_spec`](../../Algebra/RootValuation/BoundedLabels.md)
to the Weyl group acting by `Local.lieAction`, taking the bound to be
$\delta$ itself. Its level $N=2(\delta+\dim_k V)+1$ satisfies $2e<N$.
At this level the codimension formula identifies the arc codimension
with the scheme codimension of the jet stratum, hence with $C+e$, where
$C$ is `linearCost` at cutoff $\ell N$.

A point of `rootStratum` supplies a series in `cartanStratum` by definition.
This witnesses the nonemptiness required by the last clause of
`boundedLabels_spec`. For $\delta>0$ that clause gives
$\delta+1\le C+(\delta+c)$ at the same cutoff. The extra unit comes from
$c$ or from a linear vanishing condition in degree zero, since some $m_i$
is positive. Casting the inequality to the extended natural numbers gives
the claimed bound on `arcCodim`.
