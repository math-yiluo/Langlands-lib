# Proof of the dual face comparison

`Langlands.Endoscopy.MW.dualFace` proves `DualFaceStatement` by
specializing `DualFace.ofLattices`. The latter starts with two based
data $D,P$ and lattice isomorphisms $u:Y_D\to Y_P$ and $v:X_P\to X_D$
such that $\langle v(a),b\rangle_D=\langle a,u(b)\rangle_P$.
An injection of root indices must carry the coroots forward by $u$
and pull the roots back by $v$. For $x\in X_P$ its image must be
exactly $\{i\mid\langle x,\alpha_i^\vee\rangle=0\}$. This formulation
requires no choice of rational Borel.

In `DualFace.centralizer`, represent the centralizer of the cocharacter
$x$ by the affine dynamic construction. It is connected reductive and
contains the original dual torus, which remains maximal. Apply the
root calculation of `relativeRoots_centralizer_factor`, as in
`Endoscopy.Weighted.DiagramStandardLeviProof`, and the same-torus
subgroup theorem for coroots. In Chevalley coordinates, the pairing of
`charOf` with `cocharEquiv` is the original integral pairing. Thus the
centralizer root indices map exactly onto the indices with
$\langle x,\alpha_i^\vee\rangle=0$.

By hypothesis these are precisely the indices in the given image.
`DualFace.indexEquiv` matches the two index sets through their common
image. `DualFace.compare` constructs the root datum isomorphism. Its
weight map is $u$ followed by `charEquiv`.
Its coweight map uses the inverse of `cocharEquiv` followed by $v$.
The pairing and root identities
verify the transpose condition and the two root identities.

`DualFace.realize` transports the base of the canonical dual to the
centralizer, chooses a pinning for that base, and lifts the root datum
isomorphism to a pinned isomorphism. Precomposing the centralizer
inclusion with the group isomorphism preserves its image on every test
scheme, giving the required closed embedding $j$.

For the induced torus isomorphism $e$, the character formula for the lift
gives $(e^{-1})^*(y)=u(y)$. Thus $e^*(z)=u^{-1}(z)$.
`DualFace.torusPoints` evaluates this equality on complex torus sections.
The commuting square of torus inclusions then shows that $j$ carries the
section of $t$ to the section of $t\circ u^{-1}$.

For the standard face $f$, use `f.push` and `f.pull` for $u$ and $v$.
The field `f.image` gives the zeros of $\langle\alpha_i,\nu\rangle$,
which coincide by hypothesis with the required coroot zeros of $x$.
