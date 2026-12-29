# The signed sum over principal Weyl labels

`PrincipalCuts.signs` proves both conclusions of
[`PrincipalCuts.SignStatement`](LocalPrincipalSigns.md) for every classical
index. These give the finite calculation in principal cut coordinates for
Xu, Appendix A, Proposition A.1, (A.3), p. 948. Taking the test function
$F$ to be the indicator of one standard label counts the Weyl labels
projecting to it, with the sign of each stable cut set. Identifying the
labels with geometric parabolics is a separate question.

First, removing the reversal-fixed cuts commutes with reversal and leaves
no middle cut. Hence the shortened label with Boolean coordinate `false`
is standard. This proves membership for the merged case. In every other
case the original cut and its Weyl label are already standard.

For the identity, expand the sum over standard pairs by the cut coordinate
and subtract it from the sum over stable cuts. For each stable cut set
$s$ outside the merged case the difference is zero. In the merged case
write $s_0$ for the shortened cut set. The difference is

$$2(-1)^{\operatorname{rank}(s)}F(s_0,\mathrm{false}).$$

Indeed, with a middle cut there are two Weyl labels giving the same
projection and no standard term at $s$. Without one there is a single
Weyl label and the standard term has the opposite sign because of the
additional split direction.

If there is a merged set, the degree is $2(n+1)$ and the zero-based
index $n$ is fixed by reversal. Toggle this fixed cut on every stable
merged set. Stability is preserved and the condition for merging
persists, since any witness differing from its reverse by two cannot be
the fixed cut. The degree-two alternative persists as well. Toggling
leaves the shortened set unchanged and changes the rank by one. Thus
the differences cancel by a fixed-point-free involution. If reversal
has no fixed cut, there are no merged terms to sum.

For split degree two, both the empty set and the singleton middle cut
are merged by the degree condition alone. The empty set gives one Weyl
label of sign $+1$ and the singleton gives two of sign $-1$. All three
project to $(\varnothing,\mathrm{false})$, whose split rank is one.
The total coefficient $1-2=-1$ is its standard sign.
