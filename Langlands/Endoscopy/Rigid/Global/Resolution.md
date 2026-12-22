# Compatible lattice resolutions

The namespace `Langlands.Endoscopy.Rigid.Global.Resolution` constructs the
character sequences in the proof of Lemma 3.5.1 of T. Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.5 pp. 38–39. These are the sequences dual to the isogenies used in the
adelic condition of Proposition 3.5.2. The module works on the character side.

## Presentation and action

Write $M_i$ for the finite [character group](Characters.md) at any index.
The sequence is
$$0\longrightarrow X_i\longrightarrow Y_i
\xrightarrow{\mathrm{present}}M_i\longrightarrow 0.$$
Here `Y` is the permutation lattice $\mathbb Z[M_i]$ on the underlying
set of $M_i$, `present` sends $[m]$ to $m$, and `X` is the kernel.
The basis elements give surjectivity. The two lattices are finite free
over $\mathbb Z$, using the submodule theorem for a PID for $X_i$.

This choice simplifies the free group ring construction in the source.
The required freeness is over $\mathbb Z$, so it suffices to permute the
basis by the given action on $M_i$. In `actY` this is the map on finitely
supported functions induced by $m\mapsto\sigma m$. The map `present` is
equivariant by linearity and the formula on basis elements. Restriction
therefore gives `actX`. Both actions are trivial on the open subgroup
at level $i$ since its elements act trivially on the finite quotient
indexing the character coordinates.

## Transitions and their cokernels

For $i\le j$, `incY` sends $[m]$ to $[\operatorname{inflate}(m)]$.
This intertwines the presentations and actions, and restricts to `incX`.
The identity and composition laws follow from those for character inflation
and injectivity. In this way a single construction works on all levels and
can be restricted to any [tower](Band.md).

Since inflation is injective, restriction to the old basis elements gives
a left inverse `resY` on $Y$. The endomorphism `newPart` is the identity
minus `incY` composed with `resY`, so its kernel is exactly the image of
`incY`. On $X_j$ its kernel is the image of `incX`. Indeed, if an old
vector gives a relation at the new level then its image in $M_i$ inflates
to zero, hence was zero already. The two cokernels thus identify with
submodules of $Y_j$, proving `free_coker_incY` and `free_coker_incX`.
