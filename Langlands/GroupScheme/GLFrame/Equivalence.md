# The categorical property of a frame realization

`Langlands.GroupScheme.GLFrame.EquivalenceStatement` says that for each natural
number $r$, every `Realization r`, and each commutative ring $R$, the realization
functor over $R$ is full, faithful and essentially surjective. Its source is the
groupoid of finite projective $R$-modules of constant stalk rank $r$ with linear
isomorphisms. Its target is the groupoid of left fppf torsors for the general
linear group of rank $r$ on $\operatorname{Spec} R$.

This is the categorical part of the affine frame description of vector bundles.
The hypothesis `Realization r` specifies a functor by its behavior on affine
tests, including compatibility with module isomorphisms and the left action.
The conclusion is independent of any choice of coordinates for those schemes.
Existence of such functors is a separate assertion in `GLFrame.Realization`.
