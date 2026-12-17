# The kernel and the boundary homomorphism

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 4.10.2
and the proof of Proposition 4.10.3, pp. 71–72, use the kernel of
extension from \(J_a^0\) to \(J_a\) and its map to the component group.
Here \(i:J\to K\) denotes the inclusion, with \(J\) the neutral subgroup.

## The geometric statement

`NeutralKernelStatement` asks for a `PicardKernelRepresentation X i`
by a finite étale commutative group scheme over the algebraically closed
ground field. The hypotheses are those of `NeutralReductionStatement`.
The base \(X\) is irreducible, topologically noetherian, locally of finite
type and of dimension at most one. The ambient group \(K\) is smooth
affine commutative and has connected fibres over a nonempty open.

The representation concerns the presheaf of isomorphism classes of
reductions of the trivial torsor on all families, with uniqueness of
arrows when they exist and with the group law given by contracted product
and multiplication of trivializations. The étale strengthening of the
finiteness in the lemma is motivated by the finite groups of connected
components at the finitely many exceptional points. This module states
the representation assertion without proving it.

## The boundary and exactness

For any `PicardKernelRepresentation X i` called \(E\), the homomorphism
`E.boundary` goes from \(E(k)\), written additively, to
\(\pi_0(\mathrm{Bun}_J)\). Here \(J\) is affine, flat and locally of
finite presentation. Choose a reduction representing the given point,
forget the trivialization and restrict to the copy of \(X\) at the
identity parameter. Equality of the points gives isomorphic reductions,
so `boundary_point` computes the result on any representative. The
product property of \(E\) and restriction of contracted products prove
additivity.

Assuming also that \(K\) is flat and locally of finite presentation,
`range_boundary` identifies the image with the classes of reductions
of the trivial \(K\)-torsor. In one direction the pulled-back translation
action agrees on points with multiplication through the pulled-back
homomorphism. Thus a kernel object gives an equivariant map along
\(i\) to the trivial torsor upon restriction. Conversely an equivariant
map to the trivial torsor pulls back to a kernel object over the identity
parameter. Its underlying torsor restricts to the original one.

In the geometric setting above, `NeutralInclusion.exact_boundary` uses
`NeutralReductionStatement` and the fibre description for the component
map to obtain
\[
  \operatorname{im}\bigl(E(k)\to\pi_0(\mathrm{Bun}_J)\bigr)
  =\ker\bigl(\pi_0(\mathrm{Bun}_J)\to\pi_0(\mathrm{Bun}_K)\bigr).
\]
Independently, `hasGlobalDefect_zero` deduces `HasGlobalDefect X i 0`
from `NeutralKernelStatement`. A finite scheme over the field is locally
Artinian and the group has an identity point, so its dimension is zero.
This dimension concerns the neutral inclusion \(i\) only. The comparison
with a Néron model in §4.9.1 uses a different homomorphism.
