# The connected model and the normalized component sequence

`Langlands.GroupScheme.Loop.normalizedComponentSequence` proves
[`NormalizedComponentSequenceStatement`](NormalizedComponentSequence.md).
It combines the normalized model of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.8, Proposition 3.8.2, with the geometric sequence
(3.9.1) and the connected model quotient of Lemma 3.9.3 (pp. 49–51).
The twisted torsor statement, the surjection $v$ on geometric loops and
its neutral reduction criterion are hypotheses.

Put $R=K[[t]]$ and $F=K((t))$. Since $|W|$ is a unit in $K$, it remains
nonzero in $F$. The comparison `FixedWeil.baseComparison` identifies
$G_F$ with the fixed Weil group of the generic cover. The rank equality
and the free orbit of the chosen point allow `freeWeilConnected` to prove
that $G_F$ is connected.

The theorem `normalizedNeron` supplies a smooth affine model $H$ of the
fixed Weil group of the normalization, its finite type Néron property and
its greatest bounded subgroup property. For the morphism $f:G\to H$
reconstructed from the normalized comparison, `isIso_normalizedComparison`
and `AffinePointComparison.isIso_baseChange_map` give invertibility over $F$.
By `normalizedModel_compatible`, the generic identification of the model
is inverse to $f_F$.

Smooth affineness gives a presentation of the Grassmannian of $H$ by
finite type stages. The normalization is finite free over $R$, hence flat.
Applying `LaurentUnitsDescend.of_normalization` with `branchExtension`
gives descent of Laurent units up to integral units. The lemma
`LaurentUnitsDescend.discrete` then gives discreteness of the geometric
points for this presentation.

Finally, specialize the kernel criterion to the chosen presentation of
$H$ as a fixed Weil group. With the preceding facts, `picardComponentSequence`
applies to $f$ and $v$. In particular, for the relative identity components
$J\subseteq G$ and $N\subseteq H$, it identifies $\pi_0 P(J)$ with the
quotient of geometric loops by $N(R)$ via the generic identification.
Under its isomorphism with the target of $v$, the image of the special
fibre boundary consists exactly of the values of $v$ on sections in $G(R)$.
