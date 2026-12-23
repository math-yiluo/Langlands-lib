# Kernel and cokernel of a torus endomorphism

`Langlands.Endoscopy.MW.TorusIndexStatement` is a lattice form of the
determinant calculation in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.3.3 (2), p. 61. It applies
in particular to the permutation lattice on the Galois orbits of
omitted simple roots.

Let \(X\) be a finite free abelian group,
\(T=\operatorname{Hom}(X,\mathbb C^\times)\), and \(d\) an endomorphism
of \(X\). Write \(D\) for
`TorusIndex.pull d`, the map \(\chi\mapsto\chi\circ d\).
Let \(R=dX\) and assume that \(d_R=d|_R\) is injective. This assumption
holds for \(d=1-\theta\) when \(\theta\) is an automorphism of finite
order. In that case \(\ker D\) is the fixed subgroup of \(T\) for
precomposition by \(\theta\), and \(T/D(T)\) is its group of
coinvariants.

The map `kernelToCokernel D` induced by inclusion
\[
  \ker D \longrightarrow T/D(T)
\]
is surjective. Its kernel is finite and isomorphic to
\(\operatorname{Hom}(R/dR,\mathbb C^\times)\). Its order is
\(\left|\det(d_R\otimes_{\mathbb Z}\mathbb R)\right|\).
Using \(X/\ker d\simeq R\) gives the determinant on the quotient by
the fixed directions in the finite-order case. The statement concerns
this torus calculation independently of any choice of Levi.
