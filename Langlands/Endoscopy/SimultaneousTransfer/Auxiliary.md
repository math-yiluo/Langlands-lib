# Central extensions and the orbit of a lift

This is the group and twisted-space part of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.1, pp. 27–28
and I.2.4, p. 34 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The notation here is $H=G'$, $J=G'_1$, $C=C_1$. The dual embedding and
the character it determines lie outside this group construction.

`Auxiliary` uses a closed central induced torus $i:C\to J$ and the fppf
quotient $\pi:J\to H$ by it. Both groups are quasi-split connected
reductive groups. The [z-extension definition](../../GroupScheme/ZExtension.md) also
requires a simply connected derived group. I.2.1 only uses the indicated
central extension conditions here. Choose the origin in the upstairs twisted
space rationally, and its image downstairs. The automorphisms $\varphi$
and $\theta$ at these origins are geometrically inner and satisfy
$\pi\circ\varphi=\theta\circ\pi$.

The statements isolate three facts used in interpreting the orbital
integral and stable sum. They are stated here without proofs.

* `AuxiliaryActionStatement` works over a characteristic zero
  nonarchimedean local field. It asks for surjectivity and openness of
  $\pi$ on points, its rational kernel, and a right action by conjugation
  through arbitrary lifts. In particular, if $x=\pi(y)$, then
  $p^x=y^{-1}p\varphi(y)$. The orbit maps in $x$ must be continuous and
  project to the twisted orbit downstairs. The expected descent uses
  [surjectivity for induced kernels](../../GroupScheme/Torus/InducedQuotientPointSurjectivityProof.md)
  and triviality of the inner twist on the center.
* `AuxiliaryProjectionStatement` asks, in characteristic zero, for a
  [semisimple model](Source.md) at the projection of each strongly regular
  semisimple point $p$ upstairs. It includes the stabilizer inclusion
  and the assertion that every lift of a point in $H_{\pi(p)}(F)$ fixes
  $p$, where the subscript denotes the **neutral** centralizer. The
  geometric reason is that one may work over the algebraic closure with
  an ordinary semisimple element in a maximal torus. Under the central
  quotient, the neutral centralizer is the image of the neutral
  centralizer upstairs. The statement makes no demand on the other
  components downstairs.
* `StableRepresentativesStatement` asks for a finite transversal of the
  rational conjugacy classes in the stable class of a regular point
  upstairs over a characteristic zero nonarchimedean local field. As on
  p. 28, `geometricConjugate` uses the actual base changes of the points
  and conjugation over the algebraic closure. The representatives are
  regular, and coverage quantifies over **all** rational points in that
  geometric class. The usual finiteness argument uses the map to the
  first Galois cohomology of the centralizer torus. Rational conjugacy
  here uses $J(F)$, which gives precisely the same orbits as the action
  through lifts once the first statement is available.
