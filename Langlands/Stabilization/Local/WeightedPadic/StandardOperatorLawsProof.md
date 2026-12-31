# Adjacent transport from the standard operator laws

`adjacentTransportReduction` proves `AdjacentTransportReductionStatement`.
It assumes the composition, return and action statements of
`StandardOperatorLaws`. It proves the comparison in `ParabolicTransport`
throughout the intersection of the two open dense regular sets. The
deduction below uses the order of the return product and the half shift
of Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7, p. 39. The fixed-level argument is internal.

## Common coordinates

Equality of the indexed parabolics identifies the two charts at each
chamber, since the other chart field is a proof. Equality of the realizations
identifies the shift maps. Write $\sigma$ for this continuous additive shift.
By `pair`, each pair of arrows at displacement zero gives two standard
families on the common set. Their values at $s+\sigma(x)$ are the prescribed
operators at displacement $x$ from $s$.

Any two parametrizations of the same full fixed space have equal range.
`change_coord` obtains a continuous linear equivalence between the parameters
by passing through this range. In `reindex` we precompose and postcompose
operators by the coordinate equivalences. Apply that linear operation to
each coefficient of the Laurent numerator, retaining the denominator.
Evaluation commutes with this change. The defining integral holds in one
system precisely when it holds in the other, by substituting the input
vector and identifying the output section. Applying the inverse coordinate
change also identifies the existence domains, so continuation is preserved.
`arrows` uses inverse changes on the two arrows at the destination. They
cancel in the product and the forward ratio.

## Reduction to a line

Let $A_i$ go from the old base to the new one at twist $i$, in the new
block's coordinates, and $B_i$ go back. Put $X_i=B_i A_i$. We use
$A_{s+\sigma(x)}$ for the comparison operator. For the self-arrow $F_i$
of the old base, composition on the repeated triple gives $F_i^2=c F_i$.
Surjectivity gives $F_i=c\,1$ throughout the common set. Applying this to
both self-arrows in the same coordinates makes the self-product constant.

At any common regular point the wall relation of `RegularData` expresses
the adjacent return as the self-product times a fixed right factor for
small displacements annihilating the wall vector $v$. Comparing with zero
displacement gives local constancy in those directions (`on_wall`). Choose
$l$ with $l(v)=1$ by normalizing the inner product with the nonzero vector
$v$. In a small open ball about zero all shifted points remain regular.
Each slice with $x(v)$ fixed is convex, hence preconnected. The locally
constant return is constant on this slice. For $x$ sufficiently small,
$x(v)l$ lies in the same slice, which proves
$X_{s+\sigma(x)}=X_{s+\sigma(x(v)l)}$.

Set $U(r)=X_s^{-1} X_{s+\sigma(rl)}$. Invertibility gives $U(0)=1$.
Smoothness of the block arrows, continuity of the coordinate change and
real differentiability of composition of complex linear maps give
continuity of the comparison operator and differentiability of $U$ at zero.
The points at $x$ and at $\tfrac12 x(v)l$ both stay in the common set
for sufficiently small $x$.

## Two chamber orders

Use a common target coordinate space for a third chamber. Let $J_i,G_i$
be the forward and backward arrows from the old base and $J'_i,G'_i$ the
corresponding arrows from the new base. Write $P_i=G_iJ_i$, $Q_i=G'_iJ'_i$,
$t=s+\sigma(x)$ and use the abbreviations
\[
 R(F)=F_s^{-1}F_t,\qquad M(P)=P_s P_t^{-1}.
\]
In particular $R(X)=U(x(v))$. The return hypothesis gives a single
endomorphism through which $X_j$ intertwines $J_i$ and $G_i$ at every
$i$. Eliminating it shows that $X_j$ commutes with $R(J)$ and $P_i$.
Taking the new base as destination also gives commutation with $X_i$ and
$R(A)$. Interchanging the two destinations gives commutation of $P_j$ with
$R(A)$. These arguments apply at any regular twists. Passing commutation
through the inverse of $X_s$ gives the two required commutations with
$U(\tfrac12 x(v))$, without assuming scalarity.

By adjacency any root changing sign between the bases restricts to a
multiple of $v$. Its sign at the third chamber therefore agrees with
that at the base on the same side, as `sides` shows. This selects the
middle chamber for each composition and its reverse.

* On the old side, $J_i B_i=cJ'_i$ and $A_i G_i=dG'_i$. Cancelling $c$
  after applying $J'_s$ gives $R(J')A_t=A_s R(J)R(X)$. Writing
  $A_s=A_i(A_i^{-1}A_s)$ and using commutation gives
  $A_s P_i X_i=dc Q_i A_s$. Evaluate on vectors of the form $P_t X_s z$
  and use this equality at $t$ and $s$ to obtain
  $M(Q) A_s R(X)=A_s M(P)$.
* On the new side, $J'_i A_i=cJ_i$ and $B_i G'_i=dG_i$. Applying $J'_s$
  gives $R(J')A_t=A_s R(J)$. Cancelling $B_i$ gives
  $Q_i A_s X_i=cd A_s P_i$. Evaluating on vectors $P_t y$, commuting
  $R(X)$ through $P_t$ and cancelling the two nonzero constants gives
  $M(Q) A_s=A_s M(P)R(X)$.

The constants may depend on the three families but are independent of $i$.
All substitutions of vectors are surjective by regularity. Finally
`transport_at` applies the action hypothesis to $A_s$ in the given base
coordinates. Density follows from openness and density of the two regular sets.
