# Assembling integral inverse orbits

`Langlands.GroupScheme.Loop.integralOrbitSequence` proves
[`IntegralOrbitSequenceStatement`](IntegralOrbitSequence.md). Write
$R=K[[t]]$ and $F=K((t))$. For points of an affine scheme the lemma `assemble`
combines their coordinate maps by `RingHom.pi`. Composition with each ring
projection recovers the corresponding point. The lemma `coord_ext` tests
equality of morphisms to an affine scheme by these projections. Applied to
the affine base, it shows that the assembled morphism lies over the base.

Assemble the loops $g_i$ into $x\in G(F^{\mathbb N})$ and the chosen integral
extensions of $g_i^{-1}\gamma$ into $z\in V(R^{\mathbb N})$. The projection
maps commute with passage to Laurent series by `proj_extend`. Testing each
coordinate therefore gives $z|_{F^{\mathbb N}}=x^{-1}\gamma$. The invariance
of $\chi$ gives $\chi(z)=\chi(\gamma)$ over $F^{\mathbb N}$. Since the target
of $\chi$ is affine, `extend_injective` deduces the equality over
$R^{\mathbb N}$ by applying the injection $R\hookrightarrow F$ to each
coordinate of the values of global functions.

Given a translating point $t'\in J(F^{\mathbb N})$, project it to obtain
centralizer loops $j_i$. This step needs no affineness of $J$. The first
projection of the pullback identifies `referenceLoop` with composition by
the reference homomorphism $s$ (`reference`). Hence the $i$-th projection of
$p=s(t')x$ is $s(j_i)g_i$. For any global function $w$ on $G$, the lemma
`compare` gives
$$
w(p) = \bigl(w(s(j_i)g_i)\bigr)_{i\in\mathbb N}.
$$
The first part of `AffineCoordinates.affineValues` puts $w(p)$ in
`AffineCoordinates.values G p`. The assumed bound on this set therefore
gives `BoundedLoopSequence` for the translated loops, with the pole bound
allowed to depend on $w$.
