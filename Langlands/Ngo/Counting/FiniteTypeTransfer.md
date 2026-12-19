# Comparing character spaces for finite type orbit quotients

`FiniteTypeTransferStatement` formulates the refinement assertion of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 8.1.13,
p. 140, using the compact support data of `CoverDescentStatement`. It
assumes the comparison on separated schemes and the compatible localization
rows for cover pullback. It allows nonseparated orbit quotients. This
module states the comparison without proving it.

Let a commutative group scheme \(G\) act on \(X\) over the finite field
\(k\), with both schemes locally of finite type and geometric stabilizers
quasi-compact. Take discrete torsion-free subgroups \(L'\subseteq L\)
with finite index on geometric points. Suppose the fppf group quotients
\(Q'=G/L'\) and \(Q=G/L\) are represented and locally of finite type.
Suppose the orbit quotients \(Y'=X/L'\) and \(Y=X/L\) are represented
and of finite type with compatible descended actions.

There is a unique \(r:Y'\to Y\) compatible with the quotient maps from
\(X\), and it is finite étale surjective. Let \(\chi'\) and \(\chi\)
be characters on \(Q'(\bar k)\) and \(Q(\bar k)\) with equal pullbacks to
\(G(\bar k)\), valued in \(\overline{\mathbf Q}_\ell^\times\) for
\(\ell\) invertible in \(k\). Write \(H^i\) for the supplied groups
and take simultaneous eigenspaces for geometric translation pullbacks.
There is a unique family of linear isomorphisms
\[
   e_i:H^i(Y')_{\chi'}\longrightarrow H^i(Y)_\chi,
   \qquad r^* e_i(v)=v,
\]
intertwining every pair of restricted geometric Frobenius automorphisms
when they exist.

The reason for the common character hypothesis is that \(Q'\to Q\) has
geometric kernel acting by covering transformations on \(Y'\). The
character \(\chi'\) is inflated from \(\chi\) and kills this kernel.
Descent to kernel invariants therefore gives a way to recover the full
character space on \(Y\).
