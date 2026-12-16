# Real elliptic rotations and the signature of the quadratic space

The quadratic space is `EvenOrthogonal.Space m ℝ` with the bilinear form `pairing m d` of `Langlands.Endoscopy.Classical.EvenOrthogonal`. It uses the real specialization of AGIKMS, arXiv:2410.13504v3, §1.2 pp. 16–17 and Appendix A.3 pp. 140–141. The motivation for using **ordered** planes is the role of elliptic torus embeddings in the real discrete series, as in Kaletha–Mezo, arXiv:2605.06922v1, §5.2 around (5.2.2), in connection with AGIKMS Appendix E.1. The signature criterion below is a linear algebra consequence of the chosen model. This module does not identify any representation or packet.

## The criterion

Put $n=m+1$. For a vector of signs $s$ indexed by `Half m`, `Chart d s` is a real linear isometry from the quadratic space to $\mathbb C^n$ with form

$$B_s(x,y)=2\sum_i s_i\operatorname{Re}(x_i\overline{y_i}).$$

`RealEllipticSignatureStatement` states two tests.

* A chart with signs $s$ exists precisely when twice the number of positive signs equals $m+1$ for $d>0$ or $m+2$ for $d<0$.
* Some chart exists precisely when $(-1)^n d>0$.

Indeed the $m$ hyperbolic pairs each contribute one positive direction. The final plane has form $2(xx'-d yy')$, so it contributes either one or two. In the signed model each positive sign contributes two directions. Equality of positive indices determines isometry because the dimensions agree. The index can be realized by a choice of signs precisely when it is even, giving the second test. These tests include the binary case $m=0$. This file states the criterion and proves consequences conditional on it.

## Rotation homomorphisms

Given a chart, `Chart.rotate` transports multiplication by a tuple of circle elements to the full orthogonal group. The complex norms are one, so `signed_rotation` gives the isometry identity. Testing on the preimage of the vector with all coordinates one proves injectivity. Every circle element has a square root in the circle, and every orthogonal transformation has determinant $1$ or $-1$. Applying this dichotomy to the rotation by a tuple of square roots proves that the original rotation has determinant one.

The action on each vector is continuous by the coordinate formula. Evaluating on basis vectors gives continuous matrix entries, and applying the same argument to the inverse circle tuple gives continuous inverse entries. Thus `Chart.embed` is a continuous injective homomorphism into the real special orthogonal group. The theorem `RealEllipticSignatureStatement.rotations` uses the first test to produce such a homomorphism for prescribed signs. With the real discriminant criterion and its block existence and semisimplicity hypotheses, `RealEllipticSignatureStatement.of_discrete` applies the second test to a real orthogonal L-parameter with finite dual centralizer.
