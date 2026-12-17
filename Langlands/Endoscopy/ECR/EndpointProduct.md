# Independent differentiation of a repeated factor

Let $L,R$ be integral derivations of a commutative ring $A$ and let
$b$ be killed by both. Encode a factor by four values $f(a,c)$ with
Boolean flags indicating which ends are present. `Ends L R f` says
that $L$ removes the first flag when present and otherwise kills the
factor. The corresponding condition for $R$ concerns the second flag.
No global commutation hypothesis is imposed.

For each pair of subsets $s,t$ of a finite index type, `state` is
$b$ times the product of factors whose two flags at $i$ are membership
in $s$ and $t$. `remove` differentiates a product with one varying flag.
It follows from the finite product rule by dropping zero summands and
putting back the factor at the chosen index with its flag cleared.
`Ends.step` applies this twice, retaining every pair of choices,
including the terms where both ends belong to one copy.

Given integral linear maps $P_n:A\to V_n$ with
$D_j P_{d+j+d}=P_j R L$, `Ends.expansion` constructs the `PairRule`
family for $k$ copies by applying $P_n$ to each state. The full and
empty states are the images of $b f(1,1)^k$ and $b f(0,0)^k$.
This calculation is derived from the Leibniz rule to treat the repeated
block in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Appendix C.3 before Lemma C.3.1. The comparison of $D_j$ with $RL$
under evaluation is an explicit hypothesis.
