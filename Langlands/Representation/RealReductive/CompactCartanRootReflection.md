# The Weyl reflection of a compact imaginary root

Let \(X,Y\) satisfy `IsCompactCartanRootPlane` for \(\alpha\), and write
\(H=H_\alpha\), \(a=\operatorname{Im}\alpha(H)\), and \(s=B(X,X)\).
The compact Lie algebra is negative definite for the regular trace form \(B\)
by `neg_traceForm_self_pos`. Thus \(s<0\), and \([X,Y]=sH\) puts
the nonzero coroot in the compact Lie algebra. The trace-dual equation
gives \(a=-B(H,H)>0\).

`compactCartanRootReflectionRepresentative` is
\(\exp((\pi/\omega)X)\), where \(\omega=\sqrt{-sa}\). The root-plane
equations give \([X,H]=aY\) and \([X,Y]=sH\). The curve
\[
\cos(\omega t)H+\frac{a}{\omega}\sin(\omega t)Y
\]
solves \(F'=[X,F]\) with \(F(0)=H\). The proof identifies this curve
with the adjoint orbit by differentiating \(\exp(-t\operatorname{ad}X)F(t)\)
and applying `adjoint_exp_apply` from `AdjointExponential`.
At \(t=\pi/\omega\) the orbit reaches \(-H\). A vector in the kernel
of \(\operatorname{Im}\alpha\) has constant adjoint orbit, by the same
argument with a constant curve. Decomposing a Cartan vector into these two
parts gives the formula `rootReflection` from `HarishChandraParameter`.

The exponential belongs to the zero group since \(X\) is compact.
Its adjoint sends the Cartan into itself, and the image has the same
dimension as the Cartan. In inner type, `mem_cartanNormalizer_iff`
then places the representative in the normalizer of the Cartan subgroup
for a theta-stable Cartan.
