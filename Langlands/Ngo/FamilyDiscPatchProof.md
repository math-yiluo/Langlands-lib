# The Cartier diagram for a family of marked curves

`Langlands.Ngo.FamilyDisc.cartierDiagramStatement` proves
`CartierDiagramStatement` from `Langlands.Ngo.FamilyDiscPatch`. It gives
the geometric diagram needed for Cartier patching. Let $X$ be smooth of
relative dimension one and separated over a perfect field $k$. Write $Z$
for the reduced closed subscheme supported on the finite set $s$ of
closed marks, and $I$ for its ideal. For a commutative $k$-algebra $R$,
write $Z_R\subset X_R$ for the base change and $I_R$ for its ideal.

## The marked subscheme

At $x\in s$, `marked_cartier` applies
`isInvertible_vanishingIdeal_of_smoothOfRelativeDimension_one` from
`WeilConjectures.AlgebraicGeometry.Curve.ClosedPoint` to the singleton
$\{x\}$. Shrinking to an affine open avoiding the other marks identifies
$I$ there with the singleton ideal. Flat restriction preserves the
regular principal generator. Away from $s$, the unit generates $I$.
Since $R$ is flat over the field $k$, `ideal_cartier` then gives
invertibility of $I_R$.

The canonical map $\operatorname{Spec}k(x)\to Z$ identifies its source
with the open obtained by removing the other marks. Indeed the induced
map to this open is a surjective closed immersion with reduced target
(`pt_open`). The opens are disjoint and cover $Z$, so `sum_iso` identifies
their coproduct with $Z$. Each residue field is of finite type as a
$k$-algebra since the point is closed and $X$ is smooth. It is therefore
a finite extension, separable by perfectness. This proves that $Z$ is
formally unramified over $k$ (`marked_unramified`).

## The equation on a disc

Fix a mark $x$ and put $F=k(x)$. The chosen coordinate gives a map from
$\operatorname{Spec} F[[t]]$ to $X$. Let $J$ be the extension of $I$
along this map. The centre condition gives $J\subseteq(t)$. To prove
equality it suffices to find an element $tw\in J$ outside $(t^2)$,
since then $w$ has nonzero constant coefficient and is a unit
(`disc_ideal`).

If $J\subseteq(t^2)$, the map on the second truncation
$$
  \operatorname{Spec}(F[[t]]/(t^2)) \longrightarrow X_F
$$
would factor through $Z_F$. The coordinate makes this map a closed
immersion, so the factor into $Z_F$ would also be a closed immersion.
The truncation would thus be formally unramified and locally of finite
type over $F$. By `Algebra.FormallyUnramified.isReduced_of_field` its
ring would be reduced (`truncated_reduced`). But the class of $t$ is
nonzero with square zero (`truncation_nonreduced`). This contradiction
proves `marked_disc`.

Now put $A_x=F\otimes_k R$. On the disc
$D_x=\operatorname{Spec}(A_x[[t]])$ the map to $X$ uses the coefficient
map $F[[t]]\to A_x[[t]]$, which sends $t$ to $t$. Hence the extension
of $I_R$ cuts out precisely the zero section
$W_x=\operatorname{Spec}A_x$ defined by the constant coefficient map
(`zero_comap`, `disc_comap`). Multiplication by $t$ remains injective
over every coefficient ring. This proves the Cartier condition on each
disc and therefore on $D=\coprod_{x\in s} D_x$ (`discs_cartier`).

## The divisor and the overlap

The composite $W_x\to D_x\to X_R$ is the base change of the residue
point. In `zero_tensor` the centre condition and evaluation of constant
series identify the two projections with the maps from the tensor
product square. Consequently the $W_x$ form a disjoint open cover of
$Z_R$, pulled back from the residue points of $Z$. The ideal computation
also identifies $W_x$ with $D_x\times_{X_R}Z_R$ by the pullback criterion
for closed immersions. In `compare_sum` these squares induce a disjoint
open cover of $D\times_{X_R}Z_R$ by the same $W_x$, obtained by pulling
back the summand inclusions into $D$. Under the two coproduct
isomorphisms the projection to $Z_R$ is the identity on each $W_x$.
This proves `divisor_iso`, including when $s$ is empty.

The scheme $D$ is affine as a finite coproduct of affines. Its composite
map to $\operatorname{Spec}R$ is affine, and $X_R$ is separated over
$\operatorname{Spec}R$. Thus $D\to X_R$ is affine (`discs_affine`).

Finally, `away_range` identifies the open $U=(X\setminus s)_R$ with
the complement of the support of $I_R$. On $D_x$ its preimage is the
basic open where $t$ is invertible. Localization identifies this open
with $\operatorname{Spec}(A_x((t)))$ (`puncture_range`). The summands
have disjoint images, so the map from the coproduct of punctures to $D$
is an open immersion with image exactly the preimage of $U$
(`inclusion_open`, `overlap_range`). The lift to $U$ along its open
immersion gives the required arrow over $X_R$. Equality of the opens
gives the pullback square and completes `FppfTorsor.IsCartierPatch`.
