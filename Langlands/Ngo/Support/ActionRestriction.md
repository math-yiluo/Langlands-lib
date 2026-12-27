# Restricting the parameters of a geometric action

`ActionRestrictionStatement` is a functoriality assertion for the
action used in the cap construction of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §7.4.2, p. 117. The formulation by pulling
back endomorphisms before integrating in the parameter is derived.

Fix a prime \(\ell\) and a field \(k\) of positive characteristic
different from \(\ell\). All six schemes \(S,G,G',X,Z,Z'\) are
separated of finite type over \(k\), and all arrows are over \(k\).
Let \(f:X\to S\) be proper, \(g:G\to S\), \(g':G'\to S\), and
\(h:G'\to G\) with \(gh=g'\). Suppose \((p,q)\) and \((p,m)\)
both present \(Z\) as the fibre product of \(G\) with \(X\) over
\(S\), and likewise \((p',q'),(p',m')\) for \(G'\) and \(X\).
Assume \(v:Z'\to Z\) satisfies \(pv=hp'\), \(qv=q'\), \(mv=m'\).

Put \(A=f_!\mathbf 1_X\) in the bounded constructible
\(\overline{\mathbf Q}_\ell\) category. Let \(a\) on \(g^*A\) and
\(a'\) on \(g'^*A\) be geometric actions in the sense of
`IsGeometricAction`, using the displayed order of the presentations.
The comparison \(g'^*A\simeq h^*g^*A\) intertwines \(a'\) with \(h^*a\).
This is the restriction of the cube comparison to the identity on the
proper family.

If \(g\) and \(g'\) are smooth of relative dimensions \(d\) and \(e\)
respectively, there exists a push
\[
 l:g'_!\mathbf 1_{G'}(e)[2e]\longrightarrow g_!\mathbf 1_G(d)[2d]
\]
satisfying `IsHomologyPush`. Thus it comes from a map of the twisted,
shifted units by compact pushforward along \(h\) and preserves the
smooth traces. The integrated action `actionIntegral` of \(a'\) equals
the integrated action of \(a\) precomposed with \(l\otimes 1_A\).
There is no smoothness condition on \(h\).
