# Split rank from the elliptic Levi index

The map of split centers in the central deformation of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.4–8, pp. 303–309, enters `DiagramData.ofCover` through two
character bases of equal size. `DiagramCoverTori.rank_of_elliptic`
derives that equality from the dual center index, finite image of the
source action, occurrence of the twist in that action and `StarLifts`.
It uses the root rows of the cover and the target root set given by
the preimage of the source Levi roots under `Rows.ambient`.

## The two center conventions

Let $Z$ be the source fixed center for the action $\sigma$ and the
root set $M$, as defined by `CentralProjection.originalSystem`. Let
$P$ be the image of the target fixed center for $\sigma',M'$ under
`dualProjection` along the quotient $\pi$. In the common dual torus
`DiagramTorusMaps.LeviElliptic` means $[P:P\cap Z]<\infty$.
The Lean index takes the value zero for infinite index.

In a twisted `PlacedInduction` write $Z_{\rm full}$ for the full
source Levi center. The numerator in `EndoscopicLifts.coefficient`
uses $Z_{\rm full}$. By the first Levi intersection in
`inducedCenterIntersections`, $Z_{\rm full}\cap P$ is the intersection
of the fixed source center with the neutral twist-fixed torus.
Since the fixed center lies in the full center,
$Z_{\rm full}\cap P=Z\cap P$. Thus `leviIndex_fixed` identifies the
two indices. `LeviElliptic.of_placed` applies `levi_elliptic` given
the identifications of `fixedM` and `M'` with $Z$ and $P$. These
coordinate identifications are hypotheses.

## The rank inequalities

For an invariant target Levi weight $x$, its exponential belongs to
the target fixed center. The pairing defining `weightPull` gives
$\pi^*(\exp x)=\exp(\pi^*x)$, so the latter lies in $P$.
Its power by the finite index lies in $Z$. By
`expWeight_pow_mem_iff` the pulled weight itself is an invariant
source Levi weight. The resulting integral linear map `pullWeights`
is injective because composing with `back` multiplies by the positive
twist period and the character lattice is torsion-free.

For actions of finite image `rank_leviWeights` on each side identifies
the invariant Levi weight rank with the rank of the restricted
character lattice. Thus the target basis has at most as many elements
as the source basis. In the other direction `Diagram.push_injective`
embeds the source real flat into the target flat when the twist occurs
and `CompatibleAction` holds. `Characters.finrank_inside` identifies
the dimensions with the respective basis sizes. Together these give
`InvariantCut.Diagram.rank_of_elliptic`. For the pinned cover over a
Galois extension, `finiteStarImage` supplies finiteness on the target
and `StarLifts.compatible` gives the required compatibility.
