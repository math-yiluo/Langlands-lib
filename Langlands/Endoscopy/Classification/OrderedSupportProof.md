# Component support for constant terms and even translates

`orderedSupport` proves the three assertions of
[`OrderedSupportStatement`](OrderedSupport.md). Write $L$ for the packet
group and $L^\circ$ for its specified open identity subgroup. For each
ambient cut, the identity subgroup in [`Cut.leviGroup`](OrderedLevi.md)
is the inverse image of $L^\circ$ in the Levi $M$.

For groups other than even orthogonal, the point model gives containment
of every radical in $L^\circ$, and `Supported` imposes no condition.
For an even orthogonal group with $s$ in the plus subgroup, the acting
group is $L^\circ$ by `PacketTable.acting`. This gives radical containment
and puts all of $M$ in the Levi identity subgroup, so the required
vanishing outside it is automatic.

## The outer representative

Suppose the group is even orthogonal and $s$ is outside the plus
subgroup. The block index type is nonempty, since otherwise $s$ would
be zero and hence in the plus subgroup. As in `LocalAubertVirtual`, one
block has positive dimension, so the sum of the block dimensions is
positive. The degree formula and `PacketTable.components` now give
$[L:L^\circ]=2$. Thus $L^\circ$ is normal and contains every square.

1. **Radical containment.** For $u$ in a radical contracted by a central
   Levi element $b$, the continuous inclusion of the acting group in $L$
   carries $b^n u b^{-n}$ to a sequence converging to $1$. Openness gives
   some $n$ with $b^n u b^{-n}\in L^\circ$. Conjugating back gives
   $u\in L^\circ$ by normality.
2. **Normalized constant term.** Assume radical containment and take
   $m\in M\cap L^\circ$. By `Cut.embedding` and `Cut.radical`, the test
   in the [constant term](LeviCharacter.md) is evaluated at
   $k^{-1}(mu)k$ with $u$ in the radical and $k$ in the chart's compact
   subgroup. This element belongs to $L^\circ$ by multiplication and
   normality. The outer test vanishes there, so the integrand is zero
   pointwise and the normalized integral is zero at $m$.
3. **Even translates.** For any $b\in M$ and $n\in\mathbb N$, the power
   $b^{2n}=(b^2)^n$ belongs to $L^\circ$. By `GroupAction.leftTests_apply`,
   the translate at $m$ evaluates the original Levi test at $b^{-2n}m$.
   For $m\in M\cap L^\circ$ this argument is again in $M\cap L^\circ$,
   where the test vanishes. This step uses neither contraction nor
   radical containment.
