# The character isomorphism for a refined lattice

`LatticeTransferStatement` formulates the second assertion of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 8.1.13,
p. 140, for separated finite type orbit quotients.

Work over a finite field \(k\) with a commutative group scheme \(G\)
acting on \(X\), both locally of finite type. Assume quasi-compact
geometric stabilizers. Let \(L'\subseteq L\) be discrete torsion-free
subgroup schemes with finite index on geometric points. For a finitely
generated free lattice this is exactly the full-rank condition. Take
represented fppf quotients \(Q'=G/L'\), \(Q=G/L\) locally of finite type
and \(Y'=X/L'\), \(Y=X/L\) separated of finite type. Use the descended
actions, expressed by equivariance of the quotient maps.

The transition \(r:Y'\to Y\) compatible with the maps from \(X\) is
unique and finite. Suppose the characters \(\chi'\) and \(\chi\) on the
geometric points of \(Q'\) and \(Q\) induce the same character on
\(G(\bar k)\). For \(\ell\) different from the characteristic the
statement gives the unique family of linear isomorphisms
\[
 e_i:H^i_c(Y'_{\bar k},\overline{\mathbf Q}_\ell)_{\chi'}
   \longrightarrow H^i_c(Y_{\bar k},\overline{\mathbf Q}_\ell)_\chi
\]
with \(r^*e_i(v)=v\). The isomorphisms intertwine the restricted
Frobenius automorphisms whenever these are defined. The common-character
condition includes the two descents of a fixed invariant character
trivial on \(L\).

The geometric comparison in `LatticeRefinementStatement` and
`LatticeTransitionStatement` makes \(r\) a finite étale torsor under
the kernel of \(Q'\to Q\). Surjectivity of \(G(\bar k)\to Q'(\bar k)\)
from `LatticeGroupStatement` identifies \(\chi'\) with the pullback of
\(\chi\). Thus `EtaleTransferStatement` applies to these two character
spaces. Injectivity of geometric pullback determines \(e_i\) uniquely.
