# The pinned dual and its maximal datum in the chosen triplet

`Langlands.Stabilization.Descent.ParticularDual.comparison` proves
[`ComparisonStatement`](ParticularComparison.md). Fix the triplet $X$,
rational splitting $d$ and pinned arrow at the given rational origin.
By [`origin`](ParticularOriginProof.md), the change of origin preserves the
based twist. It gives `Aligned` and, in particular, a pinned lift of the
original dual scheme automorphism $\alpha$ and a positive period for it.

## Keeping the block coordinates

Take the witness $B$ of `Uses X d`. Apply the second part of
[`blocks`](ParticularBlocksProof.md) to this $B$ to obtain a normalized
chart $A$. Write $R$ for the representation, $r$ for its map on complex
points, $\sigma$ for its Weil section matrices and $t$ for `X.dualTwist`.
`Comparison.transport` uses `A.same` to express all of these matrices at
the size of the given twisted L-group. It transports the representation
and the whole section homomorphism together. In particular $\sigma(w)$ is
still the block shift by $B.q(\pi(w))$, where $\pi$ is the Weil projection.

The chart tests membership of $(g,w)$ by asking whether
$g\sigma(w)^{-1}$ lies in the image of $r$. Taking $w=1$ identifies that
image with the ambient matrix dual. Taking $g=\sigma(w)$ puts the section
in the L-group. The chart also gives continuity, the two conjugation
formulas, commutation of $t$ with the section, and a positive period for $t$.

Projecting `selected X = B.coordinates` to the Galois L-group identifies
the group in the component model from [`models`](ParticularModelsProof.md) with
`X.base.galoisL`. After this identification the heterogeneous equality of
$R$ with `bigRep` becomes an ordinary equality. Thus `Comparison.model_at`
gives the embedding $r\circ\mathtt{dualSection}$ at the chosen maximal
torus and identifies its matrix roots with the coroots of $d$.

## Centre and full fixed group

Simple connectedness persists over the algebraic closure by
`isSimplyConnectedFieldExtension`. Then `splitSimplyConnectedCorootSpan`
says that the coroots generate the entire cocharacter lattice over
$\mathbb Z$. A central complex point of the dual belongs to its scheme
centre by `mem_center_of_commute_rationalPoints`. By `dualCentre_map` it
comes from a character of that lattice trivial on every coroot. The kernel
of the corresponding additive map to `Additive ℂˣ` contains the coroot
span, so the character is trivial. This proves triviality of the centre
on complex points.

`Comparison.pinned_image` takes a closed representative $i:C\to\widehat G$
of the equalizer of $\alpha$ and the identity on all test schemes. On
complex points the image of $i$ is exactly the fixed set. The hypotheses
of [`adjointFixed`](ParticularFixedProof.md) now hold, so the image of
$C(\mathbb C)$ under $r\circ i$ is connected in the matrix topology.
By faithfulness and the chart equation
$$
  t r(x)t^{-1}=r(\alpha(x)),
$$
this image is precisely `fixed X`. Indeed every matrix in the ambient
dual lifts to some $x$, and it commutes with $t$ exactly when
$\alpha(x)=x$.

## Maximality and rigidity

Apply [`maximal`](ParticularDualProof.md) using this connectedness, the
period of $t$, the trivial prescribed cocycle and the commuting section.
The resulting global datum contains $(\sigma(w),w)$ for every $w$. Its
twisted entry is $t$, which equals the chart entry with left coefficient
one. The chart sends the trivial central cocycle to the constant identity,
so it agrees with both the prescribed cocycle and the actual one.
`DualTwist.extension` implements the twist on the pinned semidirect product
and fixes its Weil section by `DualTwist.extendsTwist`.

Finally, $C$ is affine as a closed subgroup and smooth by
`finiteOrderFixedReductive`, since a positive period is invertible over
$\mathbb C$. An element centralizing all fixed complex points centralizes
in particular the image of $C^\circ(\mathbb C)$. By
`Principal.pinnedFixedCentralizer` it belongs to the trivial centre of
$\widehat G(\mathbb C)$. A matrix in the ambient dual centralizing the
datum's dual lifts to such an element by faithfulness of $r$ and the
fixed-set equality. This proves rigidity. Every central matrix of the
ambient dual satisfies the same commutation condition, so its centre is
trivial as well.
