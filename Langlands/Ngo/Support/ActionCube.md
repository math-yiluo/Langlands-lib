# Comparing geometric actions in a commutative cube

`ActionCubeStatement` is a functoriality lemma for the action on the
pulled back direct image used in the cap construction of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §7.4.2, p. 117.
The cube formulation is derived from the product construction.

Fix a prime \(\ell\) and a field \(k\) of positive characteristic
different from \(\ell\). All eight schemes \(S,S',G,G',X,X',Z,Z'\)
are separated and of finite type over this same field \(k\), and all
arrows are morphisms over \(k\). In particular, an extension of the
ground field for which the primed schemes fail to be of finite type
over \(k\) is outside this statement.

Consider the diagram \(G\xrightarrow{g} S\xleftarrow{f} X\), with
\(f\) proper, and its primed counterpart with \(f'\) proper. Use
bounded constructible \(\overline{\mathbf Q}_\ell\) complexes. Suppose
both \((p,q)\) and \((p,m)\) present \(Z\) as the fibre product of
\(G\) with \(X\) over \(S\), and likewise for \(Z'\). There are maps
\(r:S'\to S\), \(h:G'\to G\), \(t:X'\to X\) and \(v:Z'\to Z\)
commuting with all five arrows \(g,f,p,q,m\) and their primed versions.
The side squares need only commute.

Put \(A=f_!\mathbf 1_X\) and \(A'=f'_!\mathbf 1_{X'}\).
`IsEvaluationMap` requires that the map \(b:r^*A\to A'\) satisfy
\[
 f'^*r^*A \xrightarrow{f'^*b} f'^* A' \longrightarrow \mathbf 1_{X'}
 \quad = \quad
 f'^*r^*A \simeq t^*f^*A \longrightarrow t^*\mathbf 1_X
 \simeq \mathbf 1_{X'} .
\]
Both evaluations use the counits of the proper adjunctions.
The map `actionComparison` is the composite
\[
 c:h^*g^*A \simeq g'^*r^*A \xrightarrow{g'^* b} g'^* A'.
\]

For geometric actions \(a\) and \(a'\) in the sense of
`IsGeometricAction`, the conclusion is \(c\circ h^*a=a'\circ c\).
The pair of product presentations specifies the orientation of each
action. No group law is assumed. This statement concerns the action
before integration in the parameter space.
