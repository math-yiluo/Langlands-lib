# Topological Jordan decomposition in a twisted space

`TwistedJordanStatement` is a pointwise form of Waldspurger's compact
decomposition. It separates the topological group argument from the
construction of the pinned chart and from the exponential. The statement
here is derived from the following sources.

* `waldspurger-2009-twisted-weighted-fl`, SHA-256
  `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
  §§1.4, 2.1, 4.2, pp. 107, 122, 141–142.
* `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`,
  §5.2 (1), (2), (4), pp. 55–56.

The bitorsor `B` has ordinary points `G` and twisted points `X`.
`TwistedRealization B i j` embeds the ordinary points as a closed subgroup
of `H` and identifies the two translations on `X` with multiplication
through `i`. In particular `j` is injective by simple transitivity.
The intended `H` is $G(E)\rtimes\langle\theta\rangle$ for a finite
unramified extension containing the chosen pinned origin $\dot\theta$.
Compactness means compact closure of the integral powers of `j δ`.
The choice of `j` matters for the order of a twisted point.

`IsTwistedJordan p B j δ η u` expresses $\delta=u\eta=\eta u$, where
$j(\eta)$ has finite order prime to $p$ and $u^{p^n}\to 1$ in `G`.
The existence clause requires a prime $p$, a Hausdorff topological
overgroup containing an open subgroup of topologically unipotent elements,
compactness, and some positive prime-to-$p$ power of $j(\delta)$ in $i(G)$.
The last condition is a way to implement rational descent. In the source
one first raises to the order of $\theta$ to reach $G(E)$. Its Galois
discrepancies lie in the central image of the simply connected centre.
Raising again to a common prime-to-$p$ exponent of that image removes the
discrepancies. This formulation leaves these inputs separate.

The remaining clauses apply to any such factorization. They give uniqueness,
compatibility with $g^{-1}\delta g$, the full point stabilizer as the
intersection of the stabilizers of the two factors, and a closed subgroup
test. For a closed subgroup $K$ of `G`, $u\in K$ is equivalent to some
positive prime-to-$p$ power of $j(\delta)$ lying in $i(K)$. Indeed one can
kill the finite part by a further prime-to-$p$ power, and recover $u$ as a
limit of powers of $u^m$ when $p\nmid m$, using $p^{\varphi(m)n}\equiv 1$
modulo $m$. This permits the same argument for a rational Levi or for
integral points. The statement does not assert a result about algebraic
identity components or Lie algebras.
