# The tempered source of the dual splitting and the one-block comparison

`Langlands.Endoscopy.CoTempered.swapGeometry` proves
[`SwapGeometryStatement`](SwapGeometry.md). It applies `swapGeometryOf` to
[`dualSplitting`](DualSplittingProof.md), [`summandPair`](SummandPairProof.md),
[`aubertRestriction`](AubertRestrictionProof.md) and
[`localIndependence`](../Classification/LocalIndependenceProof.md).
The key step is to use the same residual occurrence for the decomposition
of an induction and the comparison of its reflection operators.

## Multiplicity and dual induction

Let $X$ be the assigned Aubert row at the co-tempered key $x$. The
`TemperedSubset` condition makes the map from occurrences of the original
tempered packet to its support bijective. In `dualFree`, lift two occurrences
of the assigned packet through the assignment equivalence. Equality of their
labels gives equality of the original labels by injectivity of duality and
of transport along the equality of groups. Injectivity of the map to support
then identifies the original occurrences, hence also the two assigned ones.

Suppose each presentation $p$ admits `SwapGeometry`. Choose such data $Z$
for $p$, with tempered presentation $q$. The balance equation bounds the
residual degree by the degree of $x$. Thus the residual row $Y$ has an
assignment, and `sourceSubset` gives the tempered subset property at its
source. The equality of residual keys, block count and alignment come from
$Z$. For any residual assignment and any realized counts $N_t$ for $q$,
choose a splitting supplied by the realization. Applying the second part
of `dualSplitting` to `Z.images` gives `DualSplits` with the prescribed
labels. These are all the requirements of `DualInduction`.

## A specified one-block splitting

Fix realized counts $N$, a splitting $S$ and the data $Z$ for this
one-block presentation. At the given group, apply the tempered clause of
`PacketInput` to the original parameter. At a group of strictly smaller
degree, use its second clause. In either case the original packet has a
sign pairing, and compatibility provides realized counts $N_t$ for $q$.

In `compare`, choose a residual assignment $e_0$ and a tempered splitting.
The map from original residual occurrences to inducing classes is

$$
 d \longmapsto \operatorname{toSupport}\bigl(e_0(\operatorname{residualEquiv}(d))\bigr).
$$

It is onto because both maps inside `toSupport` are equivalences and every
class in the support has an occurrence. For a given class choose $d$ above
it. Dual splitting gives the direct sum labelled at $b$ by the label in
`X.packet U.J` of `Nt.matchOcc ⟨d,b⟩`. For this same $d$, `Reflection`
supplies normalization and the comparison on the whole inductions, including
`FullEndomorphisms` and the ordinary or componentwise comparison. Since $q$
also has one block, this proves `InductionComparisons`.

The original pairing is injective by the assumed tempered bijection, and
`aubertRestriction` transfers injectivity to the assigned pairing. Each
component representative $s$ satisfies $s+s=0$, so its character value
squares to one. This gives `signPair` for the assigned packet. The last
part of `summandPair` now gives `PairedInductions` for $S$ itself, preserving
the prescribed order of the two marked ranges whenever there are distinct
indices. Character independence at the original key and the supplied
`HasStarTests` complete `DiagramStages`.

## Mathematical origin and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Theorem 5.4.1 on pp. 102–103 describes the Aubert packet and the correction
of its pairing. Section 6.3 on pp. 106–108 compares the two inductions in
the maximal parabolic case of Lemma 6.3.2. The Lean proof isolates the
splitting and matching arguments. It takes the image identifications,
reflection comparison and distinguished scalar tests as hypotheses in the
one-block case and leaves the calculation of the eigenvalues separate.
