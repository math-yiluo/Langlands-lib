# Compact-finite duality for a real Banach realization

`RealSmoothBanachDualStatement` concerns the actual orthogonal group and real
matrix Lie algebra of `GL_m(ℝ)`, for every `m`. Let `U` be an admissible real
`(𝔤, K)`-module and let `a` be an injective compact and Lie intertwiner from
`U` into the genuine smooth vectors of a jointly continuous complex Banach
representation `P`. The image of `a` is assumed dense for the original
Banach norm. The algebraic module and the Banach carrier can have different
universes.

The result identifies `kDual σ`, the compact-finite part of the algebraic
linear dual of `U`, with the compact-finite genuine smooth vectors for
`NormContinuousDual.representation P`. The equivalence intertwines the
orthogonal action and the real matrix derivatives, with the dual Lie action
`RealContragredient.dualLie`. Evaluation of the resulting bounded functional
on the underlying vector of `a v` is exactly the algebraic functional applied
to `v`.

## Proof

Restriction of a genuine smooth bounded functional to `U` intertwines the
compact actions by inverse precomposition. Hence it maps compact-finite
vectors to the algebraic compact-finite dual. It is injective because the
original realization is norm dense and bounded functionals are continuous.

The smooth compact-finite functionals are norm dense in the Banach
contragredient. This follows by applying `realSmoothCompactFiniteDensity` in
the genuine smooth topology and then `dense_smoothVectors_units` to the empty
word. The norm-continuous dual separates original vectors, so the dense
compact-finite functionals also separate them. In particular their
restrictions separate the injective image of `U`. The finite-dimensional
compact multiplicity spaces and semisimplicity in `KFiniteDual` imply that a
compact-invariant subspace of the algebraic compact-finite dual separating
`U` is the whole compact-finite dual. This gives surjectivity of restriction.

The evaluation of a translated functional on a simultaneously translated
vector is constant. The product rule in the genuine smooth unit chart
therefore makes the two Lie derivatives negative transposes. The derivative
identity and compact covariance pass to the inverse of the restriction
equivalence. The evaluation formula follows from the inverse relation.

The use of compact separation is the same algebraic argument as in
`RealHilbertDualCompact`. Here the norm-continuous dual separates points by
Banach smoothing, and norm density supplies the compact-finite separating
functionals.
