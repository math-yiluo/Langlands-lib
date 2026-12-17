# Affine kernel and Lie colength for a change of model

Let $K$ be algebraically closed and put $R=K[[t]]$. Let $f:G\to G'$ be a
homomorphism of smooth affine commutative group schemes over $R$ that is
an isomorphism over $K((t))$. Smoothness and affineness imply finite type.
The local Picard functors here are the `grassmannian` functors of framed
torsor classes. `PicardLaw` specifies a natural commutative group law on
the source that agrees with multiplication of loop classes. Let $p$ be a
natural transformation from the source to the target which agrees with
$f$ on loops (`IsLoopMap`). This covers extension of structure group.

`PicardKernelStatement` asserts the existence of an affine commutative
$K$-group scheme $Q$ of finite type representing the fibre of $p$ over
the trivial framed torsor. `KernelPresentation` means natural injective
homomorphisms from $Q(A)$ into the source on **all** $K$-algebras $A$,
whose images are exactly this fibre. The statement also identifies the
Krull dimension of $Q$ with `lieColength f`, namely

$$\operatorname{length}_R\bigl(\operatorname{Lie}(G')/
      df(\operatorname{Lie}(G))\bigr).$$

Here the Lie modules use the additive groups of the kernels of reduction
from dual numbers and $df$ is `Lie.targetMapLinear`.

This is the general change of model calculation underlying Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 3.8.1 and the
calculation in §3.8, printed pp. 48–49. Its geometric origin is the quotient
of the positive loop groups by the smaller integral model. At sufficiently
high truncation, the quotient can be studied using finite jet groups, and
the lattice index of the differential measures the dimension lost by the
image at that truncation. No torus structure on the generic fibre is needed
in this formulation. The module states the result and does not prove it.
