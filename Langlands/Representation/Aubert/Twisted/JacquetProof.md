# Transport of normalized Jacquet modules

`Langlands.Aubert.Twisted.jacquetTransport` proves
[`JacquetTransportStatement`](Jacquet.md) for a smooth complex representation
\((A,\pi)\) of a locally compact nonarchimedean group \(G\). Let \(\theta\)
be a topological group automorphism and let the complex linear equivalence
\(T\) satisfy \(T\pi(g)=\pi(\theta g)T\). Write \(U'=\theta U\).

The proof works in the actual coinvariant quotients. The equivalence
`jacquetMap` specializes `Jacquet.Localization.transportEquiv` to trivial
characters. Its forward map applies \(T\) before taking the target class,
so `jacquetMap_mk` holds by definition,
\[
q_U[v]_U=[Tv]_{U'}.
\]
For each identity on classes, `Jacquet.Localization.mk_surjective` supplies
a representative \(v\).

## Haar characters and normalized action

Suppose \(U,U'\) are closed and \(M,M'=\theta M\) normalize them respectively.
For \(m\in M\), write \(m'=\theta m\in M'\). The restriction of \(\theta\)
to \(U\) intertwines conjugation by \(m\) and by \(m'\). The two transport
lemmas `closedRestrictCharacter_transport` and
`closedInverseHalfCharacter_transport` in `General.GroupTransport` therefore give
\[
\delta_U(m)=\delta_{U'}(m'),\qquad
\delta_U(m)^{-1/2}=\delta_{U'}(m')^{-1/2}.
\]
The second equality identifies the complex scalars in
`General.normalizedJacquetFunctor_obj_apply`. Using that action formula on
both sides, linearity of \(q_U\) and the intertwining identity for \(T\) give
\[
\begin{aligned}
q_U(r_U(m)[v]_U)
 &= \delta_U(m)^{-1/2}[T\pi(m)v]_{U'} \\
 &= \delta_{U'}(m')^{-1/2}[\pi(m')Tv]_{U'}
 = r_{U'}(m')q_U[v]_U.
\end{aligned}
\]
Here `subgroupEquiv_apply` identifies the underlying group element of \(m'\).

## Projections and the return map

For \(U\le N\) and \(U'\le N'=\theta N\), `transitionLinear_mk` leaves the
representative unchanged. Thus projecting before transport or after it gives
the same class \([Tv]_{N'}\).

Finally, if \(\theta^2=1\), `reverseMembership` lets us transport back from
\(U'\) to \(U\) using the same automorphism. Two applications of
`jacquetMap_mk` yield \([T(Tv)]_U\), which equals \([v]_U\) when \(T^2=1\).
Only this return identity uses the involution hypotheses.
