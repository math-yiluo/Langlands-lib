# Constructing the matrix chart

`matrixTriplet` proves `MatrixTripletStatement`. The construction adds a
commuting finite cyclic action to the induced representation of
`Langlands.Stabilization.Elliptic.DualModelConstruction`.

By `starActionContinuity`, the star action is trivial on the subgroup fixing
some finite extension of the base field. This subgroup is open and of finite
index, so the star image $B$ is finite. Let $a$ be the inverse of the based
automorphism of the triplet. It has finite order, and `pinnedTwist.star` gives
commutation with $B$. Thus $Q=\langle a\rangle\times B$ is finite and the
product of the inclusions gives a homomorphism $\varphi$ to the based
automorphisms. Use $p=(a,1)$ for the twist and $s(w)=(1,\rho(w)_*)$ for the
Weil action, where the star denotes the induced based automorphism.

Use `bigRep` with these indices, and let $S$ denote `blockShift`.
The formula `blockShift_conj` identifies conjugation by $S(q)$ on the image
of the representation with the pinned action of $\varphi(q)$. In particular
$t=S(p)$ acts by the dual twist and $\sigma(w)=S(s(w))$ acts by the prescribed
Weil action. They commute. For $(g,w)$ in the matrix L-group,
$g\sigma(w)^{-1}$ belongs to the dual image. Its conjugate by $t$ equals
$(tgt^{-1})\sigma(w)^{-1}$, which proves normalization. Applying the same
argument to $p^{-1}$ gives the inverse inclusion. The order of $p$ kills $t$.

The inverse image under $\rho$ of the open fixing subgroup lies in the kernel
of $s$, yielding continuity of $\sigma$ and closedness by `lgroup_closed`.
The closed immersion and injectivity follow from `isClosedSubgroup_bigRep`
and `rep_injective`. The algebraicity and unipotent normal subgroup claims
are `lgroup_algebraic` and `lgroup_reductive` for this finite action.

For any chart, `MatrixChart.coordinates` is multiplicative by the Weil
conjugation identity. Comparing the second components and cancelling the
common Weil matrix gives injectivity. For surjectivity choose a preimage of
$g\sigma(w)^{-1}$ in the dual. At $w=1$ the membership test gives the asserted
identity of the kernel with the represented dual.
