# Maximal commutative subgroups

Let \(G\) be a group. In the namespace `Langlands.GroupTheory`:

* `IsMaximalCommutative M` says that the subgroup \(M\le G\) is maximal among the
  commutative subgroups of \(G\): it is commutative, and every commutative
  subgroup containing it equals it. In Lean it is
  `Maximal (fun H : Subgroup G => IsMulCommutative H) M`.
* `isMaximalCommutative_iff_centralizer_eq`: \(M\) is maximal commutative exactly
  when \(M\) equals its centralizer \(Z_G(M)\).
* `IsMaximalCommutative.isMulCommutative`: a maximal commutative subgroup is
  commutative.
* `IsMaximalCommutative.center_le`: a maximal commutative subgroup contains the
  centre of \(G\).

## Proofs

A subgroup \(H\) is commutative exactly when \(H\le Z_G(H)\)
(`Subgroup.le_centralizer_iff_isMulCommutative`).

If \(M\) is maximal commutative and \(e\in Z_G(M)\), the elements of
\(M\cup\{e\}\) commute pairwise, so the subgroup they generate is commutative
(`Subgroup.isMulCommutative_closure`). It contains \(M\), hence equals \(M\) by
maximality, and \(e\in M\). Thus \(Z_G(M)\le M\), and \(M\le Z_G(M)\) because
\(M\) is commutative.

Conversely let \(Z_G(M)=M\). Then \(M\) is commutative. If \(N\supseteq M\) is
commutative, then \(N\le Z_G(N)\le Z_G(M)=M\), since the centralizer reverses
inclusions (`Subgroup.centralizer_le`).

The centre lies in every centralizer (`Subgroup.center_le_centralizer`), hence
in \(M=Z_G(M)\).

This is standard group theory; the criterion is used for covers of tori in
Weissman, *Covers of tori over local and global fields*, Amer. J. Math. 138
(2016), proof of Theorem 3.3, printed p. 1551.
