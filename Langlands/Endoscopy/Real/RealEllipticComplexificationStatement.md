# Isotropic coordinates for signed real plane embeddings

This module uses the quadratic space of AGIKMS, arXiv:2410.13504v3, §1.2 and Appendix A.3, with the bilinear form of `Langlands.Endoscopy.Classical.EvenOrthogonal`. The aim is to compare real conjugacy with conjugacy over $\mathbb C$ for the marked elliptic embeddings that occur in the setting of Appendix E.1. The stable class in the discussion of Kaletha–Mezo, arXiv:2605.06922v1, §5.2 around (5.2.2) motivates this extension of scalars. The formulas here follow directly from the signed real coordinates of `RealEllipticSignatureStatement`.

## Complex extension

Write $e$ for a signed chart with coordinates $z_i$ and signs $s_i$. `RealEllipticComplexificationStatement` asserts existence of `ComplexChart e`, a complex linear equivalence $E$ from the ambient space with scalars extended to $\mathbb C$ to a sum of ordered pairs, with three properties.

* On a real vector $x$ the $i$th pair is $(z_i(x),s_i\overline{z_i(x)})$.
* The extended bilinear form is the pullback of $\sum_i (u_i v'_i+v_i u'_i)$.
* Complex conjugation acts in the $i$th pair by $(u,v)\mapsto(s_i\bar v,s_i\bar u)$.

The first formula explains the other two. On real vectors the cross terms add to $2s_i\operatorname{Re}(z_i(x)\overline{z_i(y)})$. The signed exchange with conjugation fixes both coordinates of every real vector. Extending these identities by linearity and conjugate linearity gives the indicated formulas. The existence assertion is stated here. The module proves uniqueness by decomposing a complex vector as its real part plus $i$ times its imaginary part.

## Transitions and rotations

Given any two such extensions, `transition` is the complex orthogonal transformation $F^{-1}E$. Transitions compose by cancelling the middle chart. For equal signs the transition extends the real `transport` on real vectors. Evaluating on standard basis vectors and mapping the determinant along $\mathbb R\to\mathbb C$ gives `transition_det`.

On each pair the torus acts by $(u,v)\mapsto(a_i u,a_i^{-1}v)$. The two factors cancel in the cross terms. The signed conjugation exchanges the two weights, inducing $a_i\mapsto\bar a_i^{-1}$ as in `EllipticCohomology.sigma`. Transporting the action through $E$ yields `ComplexChart.rotate`, a homomorphism to the complex orthogonal group. Evaluation on pairs $(1,1)$ proves injectivity. Each torus tuple is a square, so the orthogonal determinant dichotomy implies that its rotation has determinant one. Finally `rotate_real` checks the action on real vectors for circle parameters using $\bar a_i=a_i^{-1}$ there.
