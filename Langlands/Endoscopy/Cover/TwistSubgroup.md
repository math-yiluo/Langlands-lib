# Subgroups containing the dual centre in a twisted L-group

`TwistSubgroupStatement` expresses the subgroup correspondence at the
start of Kaletha, *Covers of reductive groups and functoriality*,
arXiv:2209.14357v2, §3.2, p. 52. The comparison there uses the common
quotient by $Z(\widehat G)$. Here it is expressed directly in coordinates
on the underlying space of the extensions of (2.6.1).

Let `A` be a `DualExtension` for an ordinary extension $D\to E\to W$,
with $W$ and $E$ topological groups. Thus the analytic dual of the given
module identifies with $Z(D)$, acting in $E$ via `κ A`. Take any
normalized locally constant two-cocycle $t$ and inflate it along the
parameter map of `A`. Consider the following partially ordered sets.

* `OverDualCenter A` consists of subgroups of $E$ containing $Z(D)$.
* `OverTwistedCenter A t` consists of subgroups of `CoveredLGroup A t`
  containing that same centre in the twisted extension.

There is a unique order isomorphism carrying each subgroup to the same
set in the coordinates of the twist. The projection image in $W$ and
the intersection with $D$ are unchanged. Membership after conjugation
by any element of $D$ agrees in these coordinates. Hence fullness and
any condition on the dual subgroup itself are preserved. This applies
to the maximal rank setting once containment of the centre is known.
The full centre need not be central in $E$.

For each `IsTransition` cochain from $t$ to another cocycle, the unique
topological group isomorphism with the prescribed left translation
formula carries each corresponding subgroup to the same set in the new
coordinates. This formulation applies to the Galois group and to general
parameter groups and does not impose a finite order on the cocycle.
