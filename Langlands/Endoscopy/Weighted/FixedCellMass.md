# The mass of each double coset in one Frobenius twist class

`FixedCell.nonempty` refines the calculation in `Langlands.Ngo.Counting.FixedMassProof` to the individual cells used by `LocalChamberCells`. Let $P$ act on $M$ with compatible Frobenius maps $\sigma,\tau$ and fix a twisting element $p\in P$. On the rational side let $G$ act on $X$, let $H=G_x$, and fix a compact open subgroup $K$ of $G$ of Haar measure one. Use the topological and Borel hypotheses for the compact open double coset formula, in particular local compactness, Hausdorffness and second countability of $G$.

Assume `IsOrbitalModel` for $p,x,K$, unit locus $U$, kernel volume $V$ and quotient measure $\nu$. The integral cells are those $d\in H\backslash G/K$ whose chosen representative $s=d.\mathrm{out}$ satisfies $s^{-1}x\in U$. For each such cell `Representatives` supplies one object $r_d$ with twist exactly $p$. Every object with twist Frobenius-conjugate to $p$ has an arrow to some $r_d$. An arrow between two representatives forces equality of their cell indices. Their automorphism groups have positive finite orders satisfying
$$
    \frac{1}{|\operatorname{Aut}(r_d)|}=V\,\nu(H\backslash HsK).
$$
Here $H\backslash HsK$ denotes the region in the actual left quotient used by `compactOpenDoubleCoset`.

For the proof, two elements yield the same double coset precisely when an element of $H$ carries one right $K$-coset to the other. The unit transversal in the orbital model shows that if an element satisfies the unit test then so does the chosen representative of its double coset. The equivalence in the model between points with fixed twist $p$ and rational cosets in the locus takes a unique such point to $sK$. Use this point to form $r_d$.

First move any object of the twist class to twist $p$. A transporter in $H$ moving its rational coset to the chosen one gives an arrow to $r_d$ by the model's compatibility with the homomorphism $\rho:H\to P$. Conversely every arrow between the representatives lifts to such a transporter. This proves coverage and separation.

Write $J=H\cap sKs^{-1}$ and $L=\ker\rho$. The automorphism calculation `autoCard` gives $L\le J$ and identifies the order with $[J:L]$. The full inclusion of the twist class preserves this order. The compact open index calculation in `ActionOrbitalProof` gives positivity and reciprocal index $\operatorname{vol}_H(L)/\operatorname{vol}_H(J)$. The numerator equals $V$ by the model. Compatibility of the quotient measure and the normalization of $K$ give $\nu(H\backslash HsK)=1/\operatorname{vol}_H(J)$, proving the formula before summation.
