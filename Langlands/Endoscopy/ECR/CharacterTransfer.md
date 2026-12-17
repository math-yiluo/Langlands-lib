# Packet comparison by transfer to twisted general linear characters

`SymmetricBlocks.ofCharacterTransfer` constructs the stable diagram of
`StableSubspace` for a supplied injective complex linear transfer from
an invariant subspace of formal classical characters to the direct sum
of finite twisted general linear characters. One application of the
classical derivative must intertwine with `totalDerivative`. The endpoint
packet sums must lie in the subspace and transfer to the specified
characters in ranks $n$ and $m$.

`packet_comparison` gives a conditional form of Lemma C.3.1 in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3. Assume both
packets are multiplicity free and the target is nonempty. The classical
operators satisfy `CuspidalDerivative`, and the undivided order-$k$
derivative of each source member has multiplicities divisible by $k!$.
On the general linear side require $n=m+2dk$, an ordinary order-$k$
power supported on the prescribed target type, and ordinary length
zero at the next order whenever that cut exists.

The proof obtains the scalar and vanishing for the twisted general
linear characters from `totalCharacter_scalar` and
`totalCharacter_vanish`. It uses `StableSubspace.diagram` with all
ambient labels at order $k+1$. By `TwistedJacquet.member_above` each
source member has zero undivided power there. `stable_integral` gives
the stable identity, effectiveness and multiplicity one at order $k$.
Reading one target occurrence forces the scalar to be zero or one.

`packet_comparison_one` treats the base case of Corollary C.4.2. When
the ordinary first derivative equals the prescribed simple class and
the second has length zero, `totalCharacter_sign` gives a sign.
Effectiveness of first derivatives and a nonempty multiplicity-free
target force the sign to be positive. This proof uses neither classical
cuspidal identities nor a source multiplicity hypothesis. Both results
retain the one-step transfer and the endpoint equalities as hypotheses.
