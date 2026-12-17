# From geometric transporters to rational Lie elements

In the expansion of the weighted Lie integral in Halleck–Dubé,
[Proposition 16.3, p. 150](https://arxiv.org/pdf/2611.26750v1#page=150), the
index runs through rational Levi classes. The integration group is the ambient
group. This module describes the passage between the two for the classes in
one stable orbit, using the tangent kernels of the actual group schemes.

Let $K/F$ be Galois, possibly infinite. The intended application uses a
separable closure. For an affine Levi $M$, `coefficient` acts on its Lie
algebra over $K$ by change of coefficients, and `geometricAdjoint` is the
adjoint action of $M(K)$. Naturality of the adjoint action gives compatibility
with the Galois action on $M(K)$. For $M$ locally of finite type,
`fixedEquiv` identifies the Lie algebra over $F$ with the fixed points over
$K$, using [descent of Lie vectors](../../GroupScheme/Lie/GaloisFixedDescent.md).

Fix $x$ in the Lie algebra of $M$ over $F$. A transporter $g$ carries its
extension to a Galois-fixed point. `endpoint` descends that point to $x_g$,
and `extend_endpoint` proves that $x_g$ extends back to $\mathrm{Ad}(g)x$.
`representatives` selects transporters by choosing representatives of the
[orbit quotient](../StableOrbit.md). For any such choice $A$ and homomorphism
$i:M\to G$, `point` supplies the function $c\mapsto di(x_{A(c)})$ used in
[`RationalLie.ofModel`](RationalLie.md). The theorem `target_smul` gives
adjoint equivariance of $di$ on rational points by functoriality of the
differential and of the section-to-coefficient identification.

`ClassStatement` asserts that $g$ and $h$ have equal classes exactly when
there is an $m\in M(F)$ with $\mathrm{Ad}(m)x_h=x_g$. It also asserts that
for two choices of transporters over a class, the resulting ambient points
are conjugate by the image of a rational Levi point. This part is a statement.
It applies to any homomorphism $i$ of the indicated affine groups, and makes
no regularity or finiteness claim about the orbit. The class expansion in
[LieIntegral](LieIntegral.md) uses finiteness separately.
