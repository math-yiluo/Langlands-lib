# Comparing packets from ordinary endpoint removal

`SymmetricBlocks.EndpointExpansion σ τ hd k c y` requires
$n=m+2dk$ and a family of ordinary classes satisfying `PairRule` for
`ordinaryDerivative`, with both label sets equal to `Fin k`. The
full state is $c$ in rank $n$ and the empty state is $y$ in rank $m$.
There is no assumption on the higher powers. `top` and `above` give
$(k!)^2 y$ and zero respectively by the independent count in
`EndpointPairs`. For a simple $y=[Y]$, the test counting $Y$ and the
total length test therefore agree at order $k$.

`packet_of_endpoints` uses this support test in `packet_comparison`.
It assumes a stable subspace invariant under the classical derivative,
an injective transfer commuting with the one-step derivatives and
sending the two packet sums to the indicated twisted characters, the
ordinary endpoint expansion, multiplicity freedom of both packets,
a member of the target packet, the classical cuspidal derivative
identities and factorial divisibility on the source packet. It obtains
a scalar in $\{0,1\}$ for both the stable derivative and the twisted
divided derivative, individual vanishing one order above, and twisted
vanishing at every higher order. The last assertion follows by applying
`totalCharacter_vanish` to each zero ordinary class. At order one the
ordinary top has multiplicity one. `packet_comparison_one` and
nonvanishing of the simple twisted character then force the scalar to
be one.

This derives the indicated conclusions of Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, arXiv:2410.13504v3, Lemma C.3.1 and the order-one case of
Corollary C.4.2 under the stated inputs. Constructing the ordinary
expansion and establishing the transfer and classical hypotheses for
L-parameters are separate mathematical questions.
