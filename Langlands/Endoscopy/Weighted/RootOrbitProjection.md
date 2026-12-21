# Dual projection for a symmetric orbit

This module constructs the projection used for a symmetric orbit in the
splitting invariant calculation of Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.4, pp. 7–8.
It uses the [coordinate formula](RootOrbitDual.md) for the dual orbit
torus.

Given a homomorphism $p:W\to\mathrm{Gal}(K/F)$, `OrbitTorus.weilAction`
acts on dual points by precomposition with the action of $p(w)^{-1}$
on the cocharacters. In embedding coordinates this means replacing $i$
by $p(w)^{-1}i$. If $p$ has dense image, every fixed point is Galois
invariant by `fixed_of_dense`. Indeed, for any automorphism $\sigma$ and
embedding $i$, one can choose $w$ with $p(w)^{-1}i=\sigma i$, since the
subgroup fixing $i(L)$ is open. Equality on these coordinates determines
the dual point.

`DualCoroot` records a character of the degree-one term of the dual
complex for each embedding. The values are reciprocal on opposite
embeddings, respect Weil transport and are trivial on the differential.
`DualCoroot.restrict` combines these characters into a dual point.
Checking on the coordinate cocharacters proves equivariance and
triviality on the differential, so `projection` is a map of complexes.
For a cycle $z$, its image gives `fixedPoint` when the Weil image is
dense. Evaluating at the cocharacter for $i$ gives exactly the prescribed
character at $z_2$ by `fixedPoint_axis`.
