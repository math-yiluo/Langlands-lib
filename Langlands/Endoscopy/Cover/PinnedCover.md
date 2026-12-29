# The double cover and L-embedding for a pinned subgroup

`PinnedCoverStatement` combines the constructions on the two sides of
Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§3.1, pp. 45–47, equations (3.1.1)–(3.1.4). The same pair $(z,c)$ gives
the character used to push out the rational-point extension and the
central twist used in the L-embedding. The latter uses (2.6.2), p. 33.

## Realizations and assumptions

Let $F$ be a locally compact Hausdorff second countable topological ring
which is a field. Take a separable closure $K$ and write
$\Gamma=\operatorname{Gal}(K/F)$. The matrix subgroup `B.group` lies
in an ambient matrix L-group `A` over $\Gamma$. The second clause uses
`Data.EndoscopicDatum` in its given ambient matrices. In that case
`B.group` and `B.dual` are the datum's `group` and `dual`.

`PinnedCoverAt` takes an affine, locally finite type connected reductive
$H/F$ with Galois pinning data $d$. Its chosen maximal torus $T$ lies in
a rational Borel. There is a finite reduced ambient split pairing on $T$
with a base and a pinned dual realization in `A`. Assume a pinned dual
realization for $d$ in `B` with the same torus embedding $j$, and
`IsDualGroupData` for this $j$ and some initial root maps. The latter
includes a rational splitting for $d$. Assume `DualTits.TwistData`
relating the torus action to the ambient pairing action, with a locally
constant matrix section $s$ and the identity parameter map of $\Gamma$.
These are realization hypotheses. The statement does not reconstruct
$H$, the common torus or the pinnings from abstract matrix subgroups.

## One pair for both constructions

Write $f:X_*(T_{\mathrm{sc}})\to X_*(T)$ for the map from the simply
connected preimage and $g$ for the lattice projection to the algebraic
fundamental group. The section with matrix part
$m_\sigma=n(\sigma_{H,G})s_\sigma$ is locally constant and belongs over
$\sigma$ to `B.group`. A basis $e$ lifting the simple coroots is permuted
by a locally constant Galois permutation action $\pi$.

Consider all simple root families $U$ from dual group data for the same
subgroup, pinning data and $j$, adapted at one to a weak Chevalley
family for the given simple lifts. `HasCommonLabel` gives existence of
such families and a unique `IsEndoscopicLabel` pair $p=(z,c)$ for each.
Here $z$ records the defect of $m$ and $c$ records its root multipliers.
The pair squares to one. Changing the adapted family preserves $z$ and
changes $c$ by a two-torsion adjoint coboundary, so the class and the
evaluation on the dual of the quotient agree.

* The group $H$ is quasi-split. For any topological group mapping
  continuously to $\Gamma$ with ordinary `TorusInput` data for $T$ and
  $T_{\mathrm{sc}}$ natural along the torus map, `LabelCoverAt` gives
  one presentation and splitting as in §2.3, pp. 21–23. It applies to
  every square-one pair for $f$, in particular to each $p$ above.
  Evaluation gives a topologically exact central double cover of $H(F)$,
  a continuous simply connected lift and the torus pullback by evaluation
  at $z$. Equal classes give a unique isomorphism over $H(F)$ fixing the
  kernel and respecting the simply connected and universal torus lifts.
* For each adapted $U$ and its $p$, `HasLabelLMap` supplies normalized
  locally constant lifts $l$ of $c$. One action and split extension model
  work for every such lift. The corrected section acts on the torus by
  the prescribed action and carries the root maps by $\pi$ with multiplier
  one. The unique central cocycle mapping under the dual of $g$ to
  $z(\partial l)^{-1}$ gives a covered L-group with the extension and
  transition laws. The formula
  $$
  (h,\sigma)\longmapsto (h j(l_\sigma)^{-1}m_\sigma,\sigma)
  $$
  specifies a unique continuous homomorphism into `A`. It is a
  topological embedding with image `B.group`, includes `B.dual` by its
  matrices and respects projection. For another lift of the same $c$,
  `MatrixLMapTransition` gives the central change of coordinates and the
  unique equivalence with that formula commuting with the embeddings.

The two conclusions share $f$ and the pair, so this formulation uses
`LabelCoverAt` directly for the label produced by `HasCommonLabel`.
The L-group comparison here concerns lifts of a fixed representative.
Conjugating the subgroup or changing the ambient pinning as in Lemma
3.1.6 is outside this statement.
